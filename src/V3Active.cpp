// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Break always into sensitivity active domains
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2003-2027 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************
// V3Active's Transformations:
//
// Note this can be called multiple times.
//   Create a IACTIVE(initial), SACTIVE(combo)
//      ALWAYS: Remove any-edges from sense list
//          If no POS/NEG in senselist, Fold into SACTIVE(combo)
//          Else fold into SACTIVE(sequent).
//          OPTIMIZE: When support async clocks, fold into that active if possible
//      INITIAL: Move into IACTIVE
//      WIRE: Move into SACTIVE(combo)
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Active.h"

#include "V3Cfg.h"
#include "V3Const.h"
#include "V3Graph.h"
#include "V3StaticPrefix.h"
#include "V3Stats.h"

#include <unordered_map>
#include <unordered_set>

VL_DEFINE_DEBUG_FUNCTIONS;

//***** See below for main transformation engine

//######################################################################

// Extend V3GraphVertex class for use in latch detection graph

class LatchDetectGraphVertex final : public V3GraphVertex {
    VL_RTTI_IMPL(LatchDetectGraphVertex, V3GraphVertex)
public:
    enum VertexType : uint8_t { VT_BLOCK, VT_BRANCH, VT_OUTPUT };

private:
    const string m_name;  // Only used for .dot file generation
    const VertexType m_type;  // Vertex type (BLOCK/BRANCH/OUTPUT)

    string typestr() const VL_MT_SAFE {  //   "
        switch (m_type) {
        case VT_BLOCK: return "(||)";  // basic block node
        case VT_BRANCH: return "(&&)";  // if/else branch mode
        case VT_OUTPUT: return "(out)";  // var assignment
        default: return "??";  // unknown
        }
    }

public:
    LatchDetectGraphVertex(V3Graph* graphp, const string& name, VertexType type = VT_BLOCK)
        : V3GraphVertex{graphp}
        , m_name{name}
        , m_type{type} {}
    string name() const override VL_MT_STABLE { return m_name + " " + typestr(); }
    string dotColor() const override { return user() ? "green" : "black"; }
    virtual int type() const { return m_type; }
};

//######################################################################
// Extend V3Graph class for use as a latch detection graph

class LatchDetectGraph final : public V3Graph {
protected:
    LatchDetectGraphVertex* m_curVertexp = nullptr;  // Current latch detection graph vertex
    std::vector<AstVarRef*> m_outputs;  // Vector of lvalues encountered on this pass

    static LatchDetectGraphVertex* castVertexp(void* vertexp) {
        return reinterpret_cast<LatchDetectGraphVertex*>(vertexp);
    }

    // Recursively traverse the graph to determine whether every control 'BLOCK' has an assignment
    // to the output we are currently analyzing (the output whose 'user() is set), if so return
    // true. Where a BLOCK contains a BRANCH, both the if and else sides of the branch must return
    // true for the BRANCH to evaluate to true. A BLOCK however needs only a single one of its
    // siblings to evaluate true in order to evaluate true itself. On output vertex only evaluates
    // true if it is the vertex we are analyzing on this check

    bool latchCheckInternal(LatchDetectGraphVertex* vertexp) {
        bool result = false;
        switch (vertexp->type()) {
        case LatchDetectGraphVertex::VT_OUTPUT:  // Base case
            result = vertexp->user();
            break;
        case LatchDetectGraphVertex::VT_BLOCK:  // (OR of potentially many siblings)
            // cppcheck-suppress constVariableReference
            for (V3GraphEdge& edge : vertexp->outEdges()) {
                if (latchCheckInternal(castVertexp(edge.top()))) {
                    result = true;
                    break;
                }
            }
            break;
        case LatchDetectGraphVertex::VT_BRANCH:  // (AND of both sibling)
                                                 // A BRANCH vertex always has exactly 2 siblings
            LatchDetectGraphVertex* const ifp = castVertexp(vertexp->outEdges().frontp()->top());
            LatchDetectGraphVertex* const elsp = castVertexp(vertexp->outEdges().backp()->top());
            result = latchCheckInternal(ifp) && latchCheckInternal(elsp);
            break;
        }
        vertexp->user(result);
        return result;
    }

public:
    LatchDetectGraph() { clear(); }
    ~LatchDetectGraph() override { clear(); }
    // ACCESSORS
    LatchDetectGraphVertex* currentp() { return m_curVertexp; }
    void currentp(LatchDetectGraphVertex* vertexp) { m_curVertexp = vertexp; }
    // METHODS
    void begin() {
        // Start a new if/else tracking graph
        m_curVertexp = new LatchDetectGraphVertex{this, "ROOT"};
    }
    // Clear out userp field of referenced outputs on destruction
    // (occurs at the end of each combinational always block)
    // cppcheck-suppress duplInheritedMember
    void clear() {
        m_outputs.clear();
        // Calling base class clear will unlink & delete all edges & vertices
        V3Graph::clear();
        m_curVertexp = nullptr;
    }
    // Add a new control path and connect it to its parent
    LatchDetectGraphVertex* addPathVertex(LatchDetectGraphVertex* parentp, const string& name,
                                          bool branch = false) {
        m_curVertexp = new LatchDetectGraphVertex{this, name,
                                                  branch ? LatchDetectGraphVertex::VT_BRANCH
                                                         : LatchDetectGraphVertex::VT_BLOCK};
        new V3GraphEdge{this, parentp, m_curVertexp, 1};
        return m_curVertexp;
    }
    // Add an infeasible control path (e.g. the absent else of a 'unique if' chain).  An output
    // vertex with user() set represents a path that assigns every output, which is what an
    // unreachable path must do.
    void addUnreachableVertex(LatchDetectGraphVertex* parentp) {
        LatchDetectGraphVertex* const vertexp
            = new LatchDetectGraphVertex{this, "UNREACHABLE", LatchDetectGraphVertex::VT_OUTPUT};
        vertexp->user(true);
        new V3GraphEdge{this, parentp, vertexp, 1};
    }
    // Add a new output variable vertex and store a pointer to it in the user1 field of the
    // variables AstNode
    LatchDetectGraphVertex* addOutputVertex(AstVarRef* nodep) {
        LatchDetectGraphVertex* const outVertexp
            = new LatchDetectGraphVertex{this, nodep->name(), LatchDetectGraphVertex::VT_OUTPUT};
        nodep->varp()->user1p(outVertexp);
        m_outputs.push_back(nodep);
        return outVertexp;
    }
    // Connect an output assignment to its parent control block
    void addAssignment(AstVarRef* nodep) {
        LatchDetectGraphVertex* outVertexp;
        if (!nodep->varp()->user1p()) {  // Not seen this output before
            outVertexp = addOutputVertex(nodep);
        } else {
            outVertexp = castVertexp(nodep->varp()->user1p());
        }
        new V3GraphEdge{this, m_curVertexp, outVertexp, 1};
    }
    // Run latchCheckInternal on each variable assigned by the always block to see if all control
    // paths make an assignment. Detected latches are flagged in the variables AstVar
    void latchCheck(AstNode* nodep, bool latch_expected) {
        bool any_latch = false;
        for (const AstVarRef* const vrp : m_outputs) {
            LatchDetectGraphVertex* const vertp = castVertexp(vrp->varp()->user1p());
            vertp->user(true);  // Identify the output vertex we are checking paths _to_
            const bool is_latch = !latchCheckInternal(castVertexp(vertices().frontp()));
            any_latch |= is_latch;
            if (is_latch && !latch_expected) {
                nodep->v3warn(
                    LATCH,
                    "Latch inferred for signal "
                        << vrp->prettyNameQ()
                        << " (not all control paths of combinational always assign a value)\n"
                        << nodep->warnMore()
                        << "... Suggest use of always_latch for intentional latches");
                if (dumpGraphLevel() >= 9) dumpDotFilePrefixed("latch_" + vrp->name());
            }
            vertp->user(false);  // Clear again (see above)
            vrp->varp()->isLatched(is_latch);
        }
        // Should _all_ variables assigned in always_latch be latches? Probably, but this only
        // warns if none of them are
        if (latch_expected && !any_latch)
            nodep->v3warn(NOLATCH, "No latches detected in always_latch block");
    }
};

//######################################################################
// Collect existing active names

class ActiveNamer final : public VNVisitor {
    // STATE
    AstScope* m_scopep = nullptr;  // Current scope to add statement to
    AstActive* m_sActivep = nullptr;  // For current scope, the Static active we're building
    AstActive* m_iActivep = nullptr;  // For current scope, the Initial active we're building
    AstActive* m_fActivep = nullptr;  // For current scope, the Final active we're building
    AstActive* m_cActivep = nullptr;  // For current scope, the Combo active we're building

    // Map from AstSenTree (equivalence) to the corresponding AstActive created.
    std::unordered_map<VNRef<AstSenTree>, AstActive*> m_activeMap;

    // METHODS
    void addActive(AstActive* nodep) {
        UASSERT_OBJ(m_scopep, nodep, "nullptr scope");
        m_scopep->addBlocksp(nodep);
    }

    // VISITORS
    void visit(AstScope* nodep) override {
        m_scopep = nodep;
        m_sActivep = nullptr;
        m_iActivep = nullptr;
        m_fActivep = nullptr;
        m_cActivep = nullptr;
        m_activeMap.clear();
        iterateChildren(nodep);
        // Don't clear scopep, the namer persists beyond this visit
    }
    void visit(AstSenTree* nodep) override {
        // Simplify sensitivity list
        VL_DO_DANGLING(V3Const::constifyExpensiveEdit(nodep), nodep);
    }
    //--------------------
    void visit(AstNodeStmt*) override {}  // Accelerate
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

    // Specialized below for the special sensitivity classes
    template <typename T_SenItemKind>
    AstActive*& getSpecialActive();

public:
    // METHODS
    AstScope* scopep() { return m_scopep; }

    // Make a new AstActive sensitive to the given sentree and return it
    AstActive* makeActive(FileLine* const fl, AstSenTree* const senTreep) {
        AstActive* const activep = new AstActive{fl, "", senTreep};
        activep->senTreeStorep(activep->sentreep());
        addActive(activep);
        return activep;
    }

    // Make a new AstActive sensitive to the given special sensitivity class and return it
    template <typename T_SenItemKind>
    AstActive* makeSpecialActive(FileLine* const fl) {
        AstSenTree* const senTreep = new AstSenTree{fl, new AstSenItem{fl, T_SenItemKind{}}};
        return makeActive(fl, senTreep);
    }

    // Return an AstActive sensitive to the given special sensitivity class (possibly pre-created)
    template <typename T_SenItemKind>
    AstActive* getSpecialActive(FileLine* fl) {
        AstActive*& cachep = getSpecialActive<T_SenItemKind>();
        if (!cachep) cachep = makeSpecialActive<T_SenItemKind>(fl);
        return cachep;
    }

    // Return an AstActive that is sensitive to a SenTree equivalent to the given sentreep.
    AstActive* getActive(FileLine* fl, AstSenTree* sentreep) {
        UASSERT(sentreep, "Must be non-null");

        auto it = m_activeMap.find(*sentreep);
        // If found matching AstActive, return it
        if (it != m_activeMap.end()) return it->second;

        // No such AstActive yet, creat it, and add to map.
        AstSenTree* const newsenp = sentreep->cloneTree(false);
        AstActive* const activep = new AstActive{fl, "sequent", newsenp};
        activep->senTreeStorep(activep->sentreep());
        addActive(activep);
        m_activeMap.emplace(*newsenp, activep);
        return activep;
    }

    // CONSTRUCTORS
    ActiveNamer() = default;
    ~ActiveNamer() override = default;
    void main(AstScope* nodep) { iterate(nodep); }
};

template <>
AstActive*& ActiveNamer::getSpecialActive<AstSenItem::Static>() {
    return m_sActivep;
}
template <>
AstActive*& ActiveNamer::getSpecialActive<AstSenItem::Initial>() {
    return m_iActivep;
}
template <>
AstActive*& ActiveNamer::getSpecialActive<AstSenItem::Final>() {
    return m_fActivep;
}
template <>
AstActive*& ActiveNamer::getSpecialActive<AstSenItem::Combo>() {
    return m_cActivep;
}

//######################################################################
// Latch checking visitor

class ActiveLatchCheckVisitor final : public VNVisitorConst {
    // NODE STATE
    // Input:
    //  AstVar::user1p // V2LatchGraphVertex* The vertex handling this node
    const VNUser1InUse m_inuser1;
    // STATE
    LatchDetectGraph m_graph;  // Graph used to detect latches in combo always
    bool m_uniqueIfChain = false;  // Traversing the else-if chain of a 'unique if'
    // VISITORS
    void visit(AstVarRef* nodep) override {
        const AstVar* const varp = nodep->varp();
        if (nodep->access().isWriteOrRW() && varp->isSignal() && !varp->isUsedLoopIdx()
            && !varp->isFuncLocalSticky() && !varp->lifetime().isAutomatic()) {
            m_graph.addAssignment(nodep);
        }
    }
    void visit(AstIf* nodep) override {
        if (nodep->isBoundsCheck()) {
            iterateChildrenConst(nodep);
            return;
        }

        // IEEE 1800-2023 12.4.2 requires a violation report if a 'unique if' has no matching
        // condition and no explicit else.  Treat that missing else as unreachable for latch
        // detection, consistent with the V3Assert check; 'unique0 if' permits no match and
        // therefore still has a potentially latching path.
        // Note: 'priority if' is omitted because V3Assert does not currently lower it to a
        // runtime check, so suppressing LATCH would hide a latch without a diagnostic.
        const bool exhaustive = m_uniqueIfChain || nodep->uniquePragma();

        LatchDetectGraphVertex* const parentp = m_graph.currentp();
        LatchDetectGraphVertex* const branchp = m_graph.addPathVertex(parentp, "BRANCH", true);

        m_graph.addPathVertex(branchp, "IF");
        {
            VL_RESTORER(m_uniqueIfChain);
            m_uniqueIfChain = false;
            iterateAndNextConstNull(nodep->thensp());
        }

        if (exhaustive && !nodep->elsesp()) {
            m_graph.addUnreachableVertex(branchp);
        } else {
            m_graph.addPathVertex(branchp, "ELSE");
            VL_RESTORER(m_uniqueIfChain);
            m_uniqueIfChain = exhaustive && VN_IS(nodep->elsesp(), If);
            iterateAndNextConstNull(nodep->elsesp());
        }
        m_graph.currentp(parentp);
    }
    //--------------------
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    // CONSTRUCTORS
    ActiveLatchCheckVisitor(AstNode* nodep, bool expectLatch) {
        m_graph.begin();
        iterateConst(nodep);
        m_graph.latchCheck(nodep, expectLatch);
    }
    ~ActiveLatchCheckVisitor() override = default;
};

//######################################################################
// Replace unsupported non-blocking assignments with blocking assignments

class ActiveDlyVisitor final : public VNVisitor {
public:
    enum CheckType : uint8_t { CT_COMB, CT_LATCH, CT_FINAL };

private:
    // MEMBERS
    const CheckType m_check;  // Process type we are checking

    // METHODS
    void warnNonBlocking(AstNode* nodep, const char* what, const char* nbOp, const char* bOp) {
        const bool inFinal = m_check == CT_FINAL;
        const bool inLatch = m_check == CT_LATCH;
        nodep->v3warnCode(inFinal   ? V3ErrorCode::FINALDLY
                          : inLatch ? V3ErrorCode::LATCHDLY
                                    : V3ErrorCode::COMBDLY,
                          "Non-blocking " << what << " '" << nbOp << "' in "
                                          << (inFinal   ? "final block"
                                              : inLatch ? "always_latch"
                                                        : "combinational logic")
                                          << '\n'
                                          << nodep->warnMore()
                                          << "... This will be executed as a blocking " << what
                                          << " '" << bOp << "'!");
    }

    // VISITORS
    void visit(AstAssignDly* nodep) override {
        warnNonBlocking(nodep, "assignment", "<=", "=");

        // Convert to blocking assignment
        nodep->replaceWith(new AstAssign{
            nodep->fileline(),  //
            nodep->lhsp()->unlinkFrBack(),  //
            nodep->rhsp()->unlinkFrBack(),  //
            nodep->timingControlp() ? nodep->timingControlp()->unlinkFrBack() : nullptr});
        VL_DO_DANGLING(nodep->deleteTree(), nodep);
    }
    void visit(AstFireEvent* nodep) override {
        if (!nodep->isDelayed()) return;
        warnNonBlocking(nodep, "event trigger", "->>", "->");

        // Convert to blocking event trigger
        nodep->replaceWith(new AstFireEvent{
            nodep->fileline(), nodep->operandp()->unlinkFrBack(), false,
            nodep->timingControlp() ? nodep->timingControlp()->unlinkFrBack() : nullptr});
        VL_DO_DANGLING(nodep->deleteTree(), nodep);
    }

    //--------------------
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    ActiveDlyVisitor(AstNode* nodep, CheckType check)
        : m_check{check} {
        iterate(nodep);
    }
    ~ActiveDlyVisitor() override = default;
};

//######################################################################
// Whether the contents of an always procedure allow a combinational process

class ActiveCanBeCombVisitor final : public VNVisitorConst {
    // STATE
    bool m_canBeComb = true;  // Whether the contents allow a combinational process
    bool m_noExtRead = true;  // Whether it reads nothing but refrerenced vars, e.g. no $time

    // VISITORS
    void visit(AstAssignDly*) override { m_canBeComb = false; }
    void visit(AstFireEvent*) override { m_canBeComb = false; }
    void visit(AstAssignForce*) override { m_canBeComb = false; }
    void visit(AstRelease*) override { m_canBeComb = false; }
    void visit(AstAssignCont*) override { m_canBeComb = false; }
    void visit(AstDeassign*) override { m_canBeComb = false; }
    void visit(AstFork*) override { m_canBeComb = false; }
    void visit(AstNode* nodep) override {
        if (!m_canBeComb) return;  // Accelerate, nothing left to find
        if (!nodep->isPure() || nodep->isTimingControl()) {
            m_canBeComb = false;
            return;
        }
        if (!nodep->isPredictOptimizable()) m_noExtRead = false;
        iterateChildrenConst(nodep);
    }

public:
    // CONSTRUCTORS
    explicit ActiveCanBeCombVisitor(AstAlways* nodep) { iterateConst(nodep); }
    ~ActiveCanBeCombVisitor() override = default;

    // ACCESSORS
    bool canBeComb() const { return m_canBeComb; }
    bool noExtRead() const { return m_noExtRead; }
};

//######################################################################
// Active class functions

class ActiveVisitor final : public VNVisitor {
    // NODE STATE
    //  Entire netlist:
    //   AstNode::user2()               bool: Block whose writes are in m_written
    const VNUser2InUse m_user2InUse;
    //  Each call to canBeComb
    //   AstVarScope::user1()           bool: This VarScope is referenced in the sensitivity list
    //  Each call to V3Const::constify
    //   AstNode::user4()               Used by V3Const::constify, called by ActiveNamer

    // STATE
    ActiveNamer m_namer;  // Tracking of active names
    VDouble0 m_statComb;  // Number of always procedures made combinational
    std::vector<AstAlways*> m_assertps;  // Processes of assertions in the current scope
    // The blocks writing each variable, until mayChange adds their writes to m_written
    std::unordered_map<AstVarScope*, std::vector<AstNode*>> m_writerps;
    // Grains of each variable the analysed blocks might write
    std::unordered_map<AstVarScope*, VIntervalSet<uint64_t>> m_written;

    // METHODS
    // Whether the given grains of the variable might change during simulation
    bool mayChange(AstVarScope* vscp, const VIntervalSet<uint64_t>& grains) {
        const AstVar* const varp = vscp->varp();
        // Constants, and X randomization temporaries set once at initialization
        if (varp->valuep() || varp->isXTemp()) return false;
        // Written from outside the design, or through a virtual interface
        if ((varp->isPrimaryIO() && varp->isNonOutput()) || varp->isSigUserRWPublic()
            || varp->isForceable() || VN_IS(vscp->scopep()->modp(), Iface)) {
            return true;
        }
        // Otherwise only if some block might write them. Each block is analysed once, for all
        // the variables it writes.
        const auto writersIt = m_writerps.find(vscp);
        if (writersIt != m_writerps.end()) {
            for (AstNode* const blockp : writersIt->second) {
                if (blockp->user2SetOnce()) continue;
                const V3StaticPrefix prefixes{blockp};
                for (const auto& pair : prefixes.varRefs()) {
                    VIntervalSet<uint64_t>& written = m_written[pair.first];
                    written.add(pair.second.m_mayWr);
                    written.add(pair.second.m_mayRw);
                }
            }
            m_writerps.erase(writersIt);
        }
        return !(grains.minus(m_written[vscp]) == grains);
    }

    // Whether an 'always' procedure can be turned into a combinational process
    bool canBeComb(AstAlways* nodep) {
        const VNUser1InUse user1InUse;
        size_t nSenVscps = 0;  // Number of distinct variables in the sensitivity list
        for (const AstSenItem* const senItemp : nodep->sentreep()->sensespList()) {
            UASSERT_OBJ(senItemp->sensp(), senItemp, "Sensitivity without an expression");
            // Only a process sensitive to value changes alone can be combinational
            if (senItemp->edgeType() != VEdgeType::ET_CHANGED) return false;
            senItemp->sensp()->foreach([&](const AstVarRef* refp) {
                if (!refp->varScopep()->user1SetOnce()) ++nSenVscps;
            });
        }
        const ActiveCanBeCombVisitor contents{nodep};
        if (!contents.canBeComb()) return false;
        // The variables the process might read before writing them must be in its sensitivity
        // list, unless the grains read never change. Only then does a combinational process run
        // on every change that matters.
        const std::unique_ptr<CfgGraph> cfgp = CfgGraph::build(nodep->stmtsp());
        size_t nLiveSenVscps = 0;
        for (const auto& pair : V3Cfg::liveVarScopes(*cfgp)) {
            if (pair.first->user1()) {
                ++nLiveSenVscps;
                continue;
            }
            if (mayChange(pair.first, pair.second)) return false;
        }
        // A change of a variable in the list that the process does not read also runs it. That
        // only matters if it reads something other than referenced variables, e.g. $time.
        return nLiveSenVscps == nSenVscps || contents.noExtRead();
    }

    template <typename T>
    void moveUnderSpecial(AstNodeProcedure* nodep) {
        AstActive* const wantactivep = m_namer.getSpecialActive<T>(nodep->fileline());
        nodep->unlinkFrBack();
        wantactivep->addProcsp(nodep);
    }

    // VISITORS
    void visit(AstScope* nodep) override {
        VL_RESTORER_CLEAR(m_assertps);
        m_namer.main(nodep);  // Clear last scope's names, and collect this scope's existing names
        iterateChildren(nodep);
        // IEEE 1800-2023 16.14.1: The action of an assertion runs in the Reactive region. Add the
        // assertions after the other processes, so ordering prefers to run them last. This is
        // still not IEEE, but is an approximation.
        for (AstAlways* const alwaysp : m_assertps) {
            alwaysp->keyword(VAlwaysKwd::ALWAYS);
            visit(alwaysp);
        }
    }
    void visit(AstActive* nodep) override {
        // Actives are being formed, so we can ignore any already made
    }

    void visit(AstInitialStatic* nodep) override {  //
        moveUnderSpecial<AstSenItem::Static>(nodep);
    }
    void visit(AstInitial* nodep) override {
        if (nodep->inReactive()) v3Global.setHasProgramInitial();
        moveUnderSpecial<AstSenItem::Initial>(nodep);
    }
    void visit(AstFinal* nodep) override {
        const ActiveDlyVisitor dlyvisitor{nodep, ActiveDlyVisitor::CT_FINAL};
        moveUnderSpecial<AstSenItem::Final>(nodep);
    }
    void visit(AstAlways* nodep) override {
        if (!nodep->stmtsp()) {  // Empty always. Remove it now.
            VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
            return;
        }

        switch (nodep->keyword()) {
        case VAlwaysKwd::CONT_ASSIGN:
        case VAlwaysKwd::COVER_TOGGLE:  //
            moveUnderSpecial<AstSenItem::Combo>(nodep);
            return;
        case VAlwaysKwd::ALWAYS_COMB:
            moveUnderSpecial<AstSenItem::Combo>(nodep);
            ActiveDlyVisitor{nodep, ActiveDlyVisitor::CT_COMB};
            ActiveLatchCheckVisitor{nodep, false};
            return;
        case VAlwaysKwd::ALWAYS_LATCH:
            moveUnderSpecial<AstSenItem::Combo>(nodep);
            ActiveDlyVisitor{nodep, ActiveDlyVisitor::CT_LATCH};
            ActiveLatchCheckVisitor{nodep, true};
            return;
        case VAlwaysKwd::ALWAYS_STAR:
            moveUnderSpecial<AstSenItem::Combo>(nodep);
            ActiveDlyVisitor{nodep, ActiveDlyVisitor::CT_COMB};
            return;
        case VAlwaysKwd::ALWAYS_FF: {
            AstSenTree* const sentreep = nodep->sentreep();
            if (!sentreep) {
                moveUnderSpecial<AstSenItem::Initial>(nodep);
                break;
            }
            m_namer.getActive(nodep->fileline(), sentreep)->addProcsp(nodep->unlinkFrBack());
            VL_DO_DANGLING(pushDeletep(sentreep->unlinkFrBack()), sentreep);
            break;
        }
        case VAlwaysKwd::ALWAYS: {
            // 'always' without a sensitivity list loops (IEEE 1800-2023 9.2.2.1)
            AstSenTree* const sentreep = nodep->sentreep();
            if (!sentreep) {
                moveUnderSpecial<AstSenItem::Initial>(nodep);
                break;
            }
            // Turn the process into a comb process if equivalent, e.g.: 'always @(a) b = a;'
            if (canBeComb(nodep)) {
                ++m_statComb;
                moveUnderSpecial<AstSenItem::Combo>(nodep);
            } else {
                m_namer.getActive(nodep->fileline(), sentreep)->addProcsp(nodep->unlinkFrBack());
            }
            VL_DO_DANGLING(pushDeletep(sentreep->unlinkFrBack()), sentreep);
            break;
        }
        case VAlwaysKwd::ASSERT_COVER:  //
            m_assertps.push_back(nodep);
            break;
        }
    }
    void visit(AstAlwaysPostponed* nodep) override {
        // Might be empty with later optimizations, so this assertion can be removed,
        // but for now it is guaranteed to be not empty.
        UASSERT_OBJ(nodep->stmtsp(), nodep, "Should not be empty");
        // Make a new active for it, needs to be the only item under the active for V3Sched
        AstActive* const activep = m_namer.makeSpecialActive<AstSenItem::Combo>(nodep->fileline());
        activep->addProcsp(nodep->unlinkFrBack());
    }
    void visit(AstAlwaysObserved* nodep) override {
        UASSERT_OBJ(nodep->sentreep(), nodep, "Should have a sentree");
        // Make a new active for it, needs to be the only item under the active for V3Sched
        AstSenTree* const sentreep = nodep->sentreep()->unlinkFrBack();
        m_namer.makeActive(nodep->fileline(), sentreep)->addProcsp(nodep->unlinkFrBack());
    }
    void visit(AstAlwaysReactive* nodep) override {
        UASSERT_OBJ(nodep->sentreep(), nodep, "Should have a sentree");
        // Make a new active for it, needs to be the only item under the active for V3Sched
        AstSenTree* const sentreep = nodep->sentreep()->unlinkFrBack();
        m_namer.makeActive(nodep->fileline(), sentreep)->addProcsp(nodep->unlinkFrBack());
    }

    //--------------------
    void visit(AstCFunc*) override {}  // Accelerate
    void visit(AstVar*) override {}  // Accelerate
    void visit(AstVarScope*) override {}  // Accelerate
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit ActiveVisitor(AstNetlist* nodep) {
        const auto addWriters = [&](AstScope* scopep) {
            for (AstNode* const blockp : scopep->blockspList()) {
                blockp->foreach([&](AstVarRef* refp) {
                    if (refp->access().isReadOnly()) return;
                    std::vector<AstNode*>& writerps = m_writerps[refp->varScopep()];
                    if (writerps.empty() || writerps.back() != blockp) writerps.push_back(blockp);
                });
            }
        };
        // The top scope is under the AstTopScope, the others are under their modules
        addWriters(nodep->topScopep()->scopep());
        for (AstNodeModule* const modp : nodep->modulespList()) {
            for (AstNode* const stmtp : modp->stmtspList()) {
                if (AstScope* const scopep = VN_CAST(stmtp, Scope)) addWriters(scopep);
            }
        }
        iterate(nodep);
    }
    ~ActiveVisitor() override {
        V3Stats::addStat("Optimizations, Active, always made combinational", m_statComb);
    }
};

//######################################################################
// Pass 1: collect sample CFuncs and sampling events from covergroup class scopes

class CovergroupCollectVisitor final : public VNVisitor {
    // NODE STATE
    // Netlist:
    //  AstClass::user1p()  -> AstCFunc*.    The sample() CFunc for this covergroup class
    //  AstClass::user2p()  -> AstSenTree*.  Owned sampling event template (if any)

    // STATE
    AstClass* m_classp = nullptr;  // Current covergroup class context, or nullptr

    // VISITORS
    void visit(AstClass* nodep) override {
        if (!nodep->isCovergroup()) return;
        VL_RESTORER(m_classp);
        m_classp = nodep;
        iterateChildren(nodep);
    }

    void visit(AstScope* nodep) override { iterateChildren(nodep); }

    void visit(AstCFunc* nodep) override {
        if (!m_classp) return;
        if (nodep->isCovergroupSample()) m_classp->user1p(nodep);
    }

    void visit(AstCovergroup* nodep) override {
        // V3Covergroup guarantees: only supported-event covergroups survive to V3Active,
        // and they are always inside a covergroup class (so m_classp is set).
        // Unlink eventp from cgp so it survives cgp's deletion,
        // then store it in user2p for use during the second pass.
        m_classp->user2p(nodep->eventp()->unlinkFrBack());
        nodep->unlinkFrBack();
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }

    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit CovergroupCollectVisitor(AstNetlist* nodep) { iterate(nodep); }
    ~CovergroupCollectVisitor() override = default;
};

//######################################################################
// Pass 2: inject automatic sample() calls for covergroup instances

class CovergroupEventBindVisitor final : public VNVisitor {
    AstVarScope* const m_instancep;  // Variable scope for the covergroup instance being sampled
    std::unordered_set<const AstVar*> m_memberps;  // Non-static variables in the covergroup class

    void visit(AstVarRef* nodep) override {
        if (!m_memberps.count(nodep->varp())) return;
        FileLine* const fl = nodep->fileline();
        AstMemberRef* const memberRefp
            = new AstMemberRef{fl, new AstVarRef{fl, m_instancep, VAccess::READ}, nodep->varp()};
        memberRefp->access(nodep->access());
        nodep->replaceWith(memberRefp);
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    CovergroupEventBindVisitor(AstSenTree* eventp, AstClass* classp, AstVarScope* instancep)
        : m_instancep{instancep} {
        classp->foreachMember([&](AstClass* const, AstVar* const varp) {  //
            m_memberps.emplace(varp);
        });
        iterate(eventp);
    }
    ~CovergroupEventBindVisitor() override = default;
};

class CovergroupInjectVisitor final : public VNVisitor {
    // NODE STATE  (set by CovergroupCollectVisitor, consumed here)
    //  AstClass::user1p()  -> AstCFunc*.    The sample() CFunc for this covergroup class
    //  AstClass::user2p()  -> AstSenTree*.  Owned sampling event template (if any)

    // STATE
    ActiveNamer m_namer;  // Reuse active naming infrastructure

    // VISITORS
    void visit(AstScope* nodep) override {
        m_namer.main(nodep);  // Initialize active naming for this scope
        iterateChildren(nodep);
    }

    void visit(AstVarScope* nodep) override {
        // Get the underlying var
        AstVar* const varp = nodep->varp();
        UASSERT_OBJ(varp, nodep, "AstVarScope must have non-null varp");

        // Check if the variable is of covergroup class type
        const AstNodeDType* const dtypep = varp->dtypep();
        UASSERT_OBJ(dtypep, nodep, "AstVar must have non-null dtypep after V3Width");

        const AstClassRefDType* const classRefp = VN_CAST(dtypep, ClassRefDType);
        if (!classRefp) return;

        AstClass* const classp = classRefp->classp();

        // Check if this covergroup has an automatic sampling event
        AstSenTree* const eventp = VN_CAST(classp->user2p(), SenTree);
        if (!eventp) return;  // No automatic sampling for this covergroup

        // V3Covergroup guarantees every supported-event covergroup has a registered sample CFunc
        AstCFunc* const sampleCFuncp = VN_AS(classp->user1p(), CFunc);
        UASSERT_OBJ(sampleCFuncp, nodep,
                    "No sample() CFunc found for covergroup " << classp->name());

        // Create a VarRef to the covergroup instance for the method call
        FileLine* const fl = nodep->fileline();
        AstVarRef* const varrefp = new AstVarRef{fl, nodep, VAccess::READ};

        // Create the CMethodCall to sample()
        // Note: We don't pass arguments in argsp since vlSymsp is passed via argTypes
        AstCMethodCall* const cmethodCallp
            = new AstCMethodCall{fl, varrefp, sampleCFuncp, nullptr};

        cmethodCallp->dtypeSetVoid();
        cmethodCallp->argTypes("vlSymsp");

        // Clone the sensitivity for this active block. References to covergroup members need
        // to select through this particular instance; all other VarRefs retain the VarScopes
        // resolved by V3Scope.
        AstSenTree* senTreep = eventp->cloneTree(false);
        CovergroupEventBindVisitor{senTreep, classp, nodep};

        // Get or create the AstActive node for this sensitivity
        // senTreep is a template used by getActive() which clones it into the AstActive;
        // delete it afterwards as it is not added to the AST directly.
        AstActive* const activep = m_namer.getActive(fl, senTreep);
        VL_DO_DANGLING(pushDeletep(senTreep), senTreep);

        // Wrap the sample() call in an AstAlways so SchedPartition handles it
        // via visit(AstNodeProcedure*) like any other clocked always block.
        activep->addProcsp(
            new AstAlways{fl, VAlwaysKwd::ALWAYS_FF, nullptr, cmethodCallp->makeStmt()});
    }

    void visit(AstClass* nodep) override {
        iterateChildren(nodep);
        // Delete the owned sampling event template stored during collection
        if (AstSenTree* const eventp = VN_CAST(nodep->user2p(), SenTree)) {
            VL_DO_DANGLING(pushDeletep(eventp), eventp);
        }
    }

    void visit(AstActive*) override {}  // Don't iterate into actives
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit CovergroupInjectVisitor(AstNetlist* nodep) { iterate(nodep); }
    ~CovergroupInjectVisitor() override = default;
};

//######################################################################
// Active class functions

void V3Active::activeAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    { ActiveVisitor{nodep}; }  // Destruct before checking
    if (v3Global.useCovergroup()) {
        // Add automatic covergroup sampling in two focused passes.
        // user1p/user2p on AstClass span both passes; guards must outlive both visitors.
        const VNUser1InUse user1InUse;
        const VNUser2InUse user2InUse;
        CovergroupCollectVisitor{nodep};  // Pass 1: collect CFuncs and events into user#p
        CovergroupInjectVisitor{nodep};  // Pass 2: inject sample() calls, delete user2p events
    }
    V3Global::dumpCheckGlobalTree("active", 0, dumpTreeEitherLevel() >= 3);
}
