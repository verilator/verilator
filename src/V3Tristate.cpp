// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Deals with tristate logic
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
// V3Tristate's Transformations:
//
// Modify the design to expand tristate logic into its
// corresponding two state representation. At the lowest levels,
//
// In detail:
//
// Over each module, from child to parent:
//   Validate all net AstAlias statements for net-type compatibility and self or
//   duplicate direct bit-pair intervals (IEEE 1800-2023 10.11), and lower those
//   involving slices, concatenations, or ports (plus bare internal aliases
//   transitively sharing those nets) before graphing:
//     - Propagate slice endpoints across aligned slice pairs to partition each
//       touched net into atomic cut intervals, union aligned intervals into
//       equivalence classes, and choose one "canonical" representative slice per
//       class (IO before internal, lower declaration rank, then lower LSB).
//     - Rewrite references to non-canonical slices into canonical slices/concats,
//       delete fully merged child port pins, and record port-to-port mappings
//       for parent modules. Non-net or incompatible-net-type port connections,
//       primary IO rewrites, and AstVarXRefs to rewritten nets are reported as
//       UNSUPPORTED.
//     - After tristate insertion, emit continuous "shadow" assigns from canonical
//       slices back to rewritten internal nets so their values remain observable.
//     - Standalone bare internal aliases remain for V3LinkDot::linkDotScope
//       after validation.
//   Build a graph, connecting signals together so we can propagate tristates
//     Variable becomes tristate with
//       VAR->isInout
//       VAR->isPullup/isPulldown (converted to AstPullup/AstPulldown
//       BufIf0/1
//   All variables on the LHS need to become tristate when there is:
//       CONST-> with Z value on the RHS of an assignment
//       AstPin with lower connection a tristate
//       A tristate signal on the RHS
//       (this can't generally be determined until that signal is resolved)
//   When LHS becomes tristate, then mark all RHS nodes as tristate
//   so any tristate varrefs on the right will propagate.
//
// Walk graph's tristate indication on each logic block with tristates
// propagating downstream to every other logic block.
//
// Expressions that have Z in them are converted into two state
// drivers and corresponding output enable signals are generated.
// These enable signals get transformed and regenerated through any
// logic that they may go through until they hit the module level.  At
// the module level, all the output enable signals from what can be
// many tristate drivers are combined together to produce a single
// driver and output enable. If the signal propagates up into higher
// modules, then new ports are created for the signal with
// suffixes __en and __out. The original port is turned from an inout
// to an input and the __out port carries the output driver signal and
// the __en port carried the output enable for that driver.
//
// Unpacked arrays preserve their dimensions in the driver and enable signals.
// Resolution operations recursively traverse unpacked dimensions until reaching
// the packed data, then apply bitwise operations to whole packed vectors.
// Element and slice selections apply to both the data and its enable mask.
// The mask marks the driven bits within the selection.
//
// Note 1800-2012 adds user defined resolution functions. This suggests
// long term this code should be scoped-based and resolve all nodes at once
// rather than hierarchically. If/when that is done, make sure to avoid
// duplicating vars and logic that is common between each instance of a
// module.
//
//----------------------------------------------------------------------
//
// Another thing done in this phase is signal strength handling.
//
// Currently they are only supported in assignments and gates parsed as assignments (see verilog.y)
// when any of the cases occurs:
// - it is possible to statically resolve all drivers,
// - all assignments that passed the static resolution have symmetric strengths (the same strength
// is related to both 0 and 1 values).
//
// It is possible to statically resolve all drivers when the strongest assignment has RHS marked as
// non-tristate. If the RHS is equal to z, that assignment has to be skipped. Since the value may
// be not known at Verilation time, cases with tristates on RHS can't be handled statically.
//
// Static resolution is split into 2 parts.
// First part can be done before tristate propagation. It is about removing assignments that are
// weaker or equally strong as the strongest assignment with constant on RHS that has all bits
// the same (equal to 0 or 1). It is done in the following way:
// - The assignment of value 0 (size may be greater than 1), that has greatest strength (the
// one corresponding to 0) of all other assignments of 0, has to be found.
// - The same is done for value '1 and strength corresponding to value 1.
// - The greater of these two strengths is chosen. If they are equal the one that corresponds
// to 1 is taken as the greatest.
// - All assignments, that have strengths weaker or equal to the one that was found before, are
// removed. They are the assignments with constants on the RHS and also all assignments that have
// both strengths non-greater that the one was found, because they are weaker no matter what is on
// RHS.
//
// Second part of static resolution is done after tristate propagation.
// At that moment it is known that some expressions can't be equal to z. The exact value is
// unknown (except the ones with constants that were handled before), so weaker of both strengths
// has to be taken into account. All weaker assignments can be safely removed. It is done in
// similar way to the first part:
// - The assignment with non-tristate RHS with the greatest weaker strength has to be found.
// - Then all not stronger assignments can be removed.
//
// All assignments that are stronger than the strongest with non-tristate RHS are then tried to be
// handled dynamically. Currently it is supported only on assignments with symmetric strengths.
// In this case, the exact value of the RHS doesn't matter. It only matters if it equals z or not.
// Such assignments are handled by changing the values to z of these bits that are overwritten by
// stronger assignments. Then all assignments can be aggregated as they would have equal strengths
// (by | on them and their __en expressions). To change the value to z, the RHS should be & with
// negation of __en expression of stronger assignments. Changing RHS's __en expression is not
// needed, because it will be then aggregated with __en expression of stronger assignments using |,
// so & with the negation can be safely skipped.
// So the values of overwritten bits are actually changed to 0, which doesn't affect stronger
// assignments, because | operation was used.
//
// Dynamic handling is implemented in the following way:
// - group the assignments by their strengths,
// - handle assignments of the same strength by aggregating values with |
// - assign results to var__strength and var__strength__en variables
// - aggregate the results:
// orp = orp | (var__strength & ~enp)
// enp = enp | var__strength__en,
// where orp is aggregated value and enp is aggregated __en value.
//
// There is a possible problem with equally strong assignments, because multiple assignments with
// the same strength, but different values should result in x value, but these values are
// unsupported.
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Tristate.h"

#include "V3Const.h"
#include "V3Graph.h"
#include "V3Inst.h"
#include "V3Stats.h"
#include "V3VNUserAllocator.h"

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################

class TristateBaseVisitor VL_NOT_FINAL : public VNVisitor {
public:
    // METHODS
};

//######################################################################
// Graph support classes

class TristateVertex final : public V3GraphVertex {
    VL_RTTI_IMPL(TristateVertex, V3GraphVertex)
    AstNode* const m_nodep;  // Node this vertex represents
    bool m_isTristate = false;  // Logic indicates a tristate
    bool m_feedsTri = false;  // Propagates to a tristate node (on RHS)
    bool m_processed = false;  // Tristating was cleaned up
public:
    TristateVertex(V3Graph* graphp, AstNode* nodep)
        : V3GraphVertex{graphp}
        , m_nodep{nodep} {}
    ~TristateVertex() override = default;
    // ACCESSORS
    AstNode* nodep() const VL_MT_STABLE { return m_nodep; }
    const AstVar* varp() const { return VN_CAST(nodep(), Var); }
    string name() const override {
        return ((isTristate() ? "tri\\n"
                 : feedsTri() ? "feed\\n"
                              : "-\\n")
                + (nodep()->prettyTypeNameQ() + " " + cvtToHex(nodep())));
    }
    string dotColor() const override {
        return (varp() ? (isTristate() ? "darkblue"
                          : feedsTri() ? "blue"
                                       : "lightblue")
                       : (isTristate() ? "darkgreen"
                          : feedsTri() ? "green"
                                       : "lightgreen"));
    }
    FileLine* fileline() const override { return nodep()->fileline(); }
    bool isTristate() const VL_MT_SAFE { return m_isTristate; }
    void isTristate(bool flag) { m_isTristate = flag; }
    bool feedsTri() const VL_MT_SAFE { return m_feedsTri; }
    void feedsTri(bool flag) { m_feedsTri = flag; }
    bool processed() const { return m_processed; }
    void processed(bool flag) { m_processed = flag; }
};

//######################################################################

class TristateGraph final {
    // NODE STATE
    //   AstVar::user4p         -> TristateVertex* for variable being built
    // VNUser4InUse     m_inuser4;   // In visitor below

    // TYPES
public:
    using VarVec = std::vector<AstVar*>;

private:
    // MEMBERS
    V3Graph m_graph;  // Logic graph

public:
    // CONSTRUCTORS
    TristateGraph() { clearAndCheck(); }
    virtual ~TristateGraph() { clearAndCheck(); }
    VL_UNCOPYABLE(TristateGraph);

private:
    // METHODS

    TristateVertex* makeVertex(AstNode* nodep) {
        TristateVertex* vertexp = reinterpret_cast<TristateVertex*>(nodep->user4p());
        if (!vertexp) {
            UINFO(6, "         New vertex " << nodep);
            vertexp = new TristateVertex{&m_graph, nodep};
            nodep->user4p(vertexp);
        }
        return vertexp;
    }

    // METHODS - Graph optimization
    void graphWalkRecurseFwd(TristateVertex* vtxp, int level) {
        // Propagate tristate forward to all sinks
        // For example if on a CONST, propagate through CONCATS to ASSIGN
        // to LHS VARREF of signal to tristate
        if (!vtxp->isTristate()) return;  // tristate involved
        if (vtxp->user() == 1) return;
        vtxp->user(1);  // Recursed
        UINFO(9, "  Mark tri " << level << "  " << vtxp);
        if (!vtxp->varp()) {  // not a var where we stop the recursion
            for (V3GraphEdge& edge : vtxp->outEdges()) {
                TristateVertex* const vvertexp = static_cast<TristateVertex*>(edge.top());
                // Doesn't hurt to not check if already set, but by doing so when we
                // print out the debug messages, we'll see this node at level 0 instead.
                if (!vvertexp->isTristate()) {
                    vvertexp->isTristate(true);
                    graphWalkRecurseFwd(vvertexp, level + 1);
                }
            }
        } else {
            // A variable is tristated.  Find all of the LHS VARREFs that
            // drive this signal; they now need tristate drivers
            for (V3GraphEdge& edge : vtxp->inEdges()) {
                TristateVertex* const vvertexp = static_cast<TristateVertex*>(edge.fromp());
                if (const AstVarRef* const refp = VN_CAST(vvertexp->nodep(), VarRef)) {
                    if (refp->access().isWriteOrRW()
                        // Doesn't hurt to not check if already set, but by doing so when we
                        // print out the debug messages, we'll see this node at level 0 instead.
                        && !vvertexp->isTristate()) {
                        vvertexp->isTristate(true);
                        graphWalkRecurseFwd(vvertexp, level + 1);
                    }
                }
            }
        }
    }
    void graphWalkRecurseBack(TristateVertex* vtxp, int level) {
        // Called only on a tristate node; propagate a feedsTri attribute "backwards"
        // towards any driving nodes, i.e. from a LHS VARREF back to a driving RHS VARREF
        // This way if the RHS VARREF is also tristated we'll connect the
        // enables up to the LHS VARREF. Otherwise if not marked
        // feedsTri() we'll drop the LHS' enables, if any
        if (!(vtxp->isTristate() || vtxp->feedsTri())) return;  // tristate involved
        if (vtxp->user() == 3) return;
        vtxp->user(3);  // Recursed
        UINFO(9, "  Mark feedstri " << level << "  " << vtxp);
        if (!vtxp->varp()) {  // not a var where we stop the recursion
            for (V3GraphEdge& edge : vtxp->inEdges()) {
                TristateVertex* const vvertexp = static_cast<TristateVertex*>(edge.fromp());
                // Doesn't hurt to not check if already set, but by doing so when we
                // print out the debug messages, we'll see this node at level 0 instead.
                if (!vvertexp->feedsTri()) {
                    vvertexp->feedsTri(true);
                    graphWalkRecurseBack(vvertexp, level + 1);
                }
            }
        }
    }
    static void graphWalkRecurseForwarded(TristateVertex* const vtxp) {
        // Follow only data paths on which the source's enable is used.
        if (!vtxp->feedsTri() || vtxp->isTristate() || vtxp->varp()) return;
        vtxp->isTristate(true);
        for (const V3GraphEdge& edge : vtxp->outEdges()) {
            graphWalkRecurseForwarded(static_cast<TristateVertex*>(edge.top()));
        }
    }

public:
    // METHODS
    bool empty() const { return m_graph.empty(); }
    void clearAndCheck() {
        for (V3GraphVertex& vtx : m_graph.vertices()) {
            const TristateVertex& vvertex = static_cast<TristateVertex&>(vtx);
            if (vvertex.isTristate() && !vvertex.processed()) {
                // Not v3errorSrc as no reason to stop the world
                vvertex.nodep()->v3warn(E_UNSUPPORTED, "Unsupported tristate construct"
                                                       " (in graph; not converted): "
                                                           << vvertex.nodep()->prettyTypeNameQ());
            }
        }
        m_graph.clear();
        AstNode::user4ClearTree();  // Wipe all node user4p's that point to vertexes
    }
    void graphWalk(AstNodeModule* nodep) {
        UINFO(9, " Walking " << nodep);
        for (V3GraphVertex& vtx : m_graph.vertices()) {
            graphWalkRecurseFwd(static_cast<TristateVertex*>(&vtx), 0);
        }
        for (V3GraphVertex& vtx : m_graph.vertices()) {
            graphWalkRecurseBack(static_cast<TristateVertex*>(&vtx), 0);
        }
        for (V3GraphVertex& vtx : m_graph.vertices()) {
            const TristateVertex* const vtxp = static_cast<TristateVertex*>(&vtx);
            if (!vtxp->isTristate() || !vtxp->varp()) continue;
            for (const V3GraphEdge& edge : vtxp->outEdges()) {
                graphWalkRecurseForwarded(static_cast<TristateVertex*>(edge.top()));
            }
        }
        if (dumpGraphLevel() >= 9) m_graph.dumpDotFilePrefixed("tri_pos__" + nodep->name());
    }
    void associate(AstNode* fromp, AstNode* top) {
        new V3GraphEdge{&m_graph, makeVertex(fromp), makeVertex(top), 1};
    }
    void deleteVerticesFromSubtreeRecurse(AstNode* nodep) {
        if (!nodep) return;
        // Skip vars, because they may be connected to more than one varref
        if (!VN_IS(nodep, Var)) {
            TristateVertex* const vertexp = reinterpret_cast<TristateVertex*>(nodep->user4p());
            if (vertexp) vertexp->unlinkDelete(&m_graph);
        }
        if (AstNode* const refp = nodep->op1p()) deleteVerticesFromSubtreeRecurse(refp);
        if (AstNode* const refp = nodep->op2p()) deleteVerticesFromSubtreeRecurse(refp);
        if (AstNode* const refp = nodep->op3p()) deleteVerticesFromSubtreeRecurse(refp);
        if (AstNode* const refp = nodep->op4p()) deleteVerticesFromSubtreeRecurse(refp);
    }
    void setTristate(AstNode* nodep) { makeVertex(nodep)->isTristate(true); }
    bool isTristate(const AstNode* nodep) {
        const TristateVertex* const vertexp = reinterpret_cast<TristateVertex*>(nodep->user4p());
        return vertexp && vertexp->isTristate();
    }
    bool feedsTri(const AstNode* nodep) {
        const TristateVertex* const vertexp = reinterpret_cast<TristateVertex*>(nodep->user4p());
        return vertexp && vertexp->feedsTri();
    }
    void didProcess(AstNode* nodep, bool quiet = false) {
        if (TristateVertex* const vertexp = reinterpret_cast<TristateVertex*>(nodep->user4p())) {
            // We don't warn if no vertexp->isTristate() as the creation
            // process makes midling nodes that don't have it set
            vertexp->processed(true);
        } else if (!quiet) {
            // Not v3errorSrc as no reason to stop the world
            nodep->v3warn(E_UNSUPPORTED,
                          "Unsupported tristate construct (not in propagation graph): "
                              << nodep->prettyTypeNameQ());
        }
    }
    // ITERATOR METHODS
    VarVec tristateVars() {
        // Return all tristate variables
        VarVec v;
        for (const V3GraphVertex& vtx : m_graph.vertices()) {
            const TristateVertex& vvertex = static_cast<const TristateVertex&>(vtx);
            if (vvertex.isTristate()) {
                if (AstVar* const nodep = VN_CAST(vvertex.nodep(), Var)) v.push_back(nodep);
            }
        }
        return v;
    }
};

//######################################################################
// Read a packed output stream back in the child's bit order after changing it to an input.
class TristateStreamReadVisitor final : public VNVisitor {
    // STATE
    AstNodeModule* const m_modp;  // Module receiving readback temporaries
    int& m_unique;  // Module-local temporary numbering

    // VISITORS
    void visit(AstNodeStream* nodep) override {
        iterateChildren(nodep);
        if (!nodep->lhsp()->dtypep()->skipRefp()->isIntegralOrPacked()) return;
        AstNodeExpr* const fromp = V3Const::constifyEdit(nodep->lhsp()->unlinkFrBack());
        if (VN_IS(nodep, StreamL)) {
            const int slice
                = std::min<uint32_t>(VN_AS(nodep->rhsp(), Const)->toUInt(), fromp->width());
            const int remainder = fromp->width() % slice;
            nodep->lhsp(fromp);
            if (remainder) {
                // Unpacking leaves the short slice at the LSB. Read it first when
                // reconstructing the child's stream (IEEE 1800-2023 11.4.14.3).
                // Evaluate the operand once so nested streams do not duplicate readback trees.
                AstVar* const readp
                    = new AstVar{nodep->fileline(), VVarType::MODULETEMP,
                                 "__VtriStreamRead" + cvtToStr(m_unique++), fromp->dtypep()};
                m_modp->addStmtsp(readp);
                m_modp->addStmtsp(new AstAlways{new AstAssignW{
                    nodep->fileline(), new AstVarRef{nodep->fileline(), readp, VAccess::WRITE},
                    fromp->unlinkFrBack()}});
                AstNodeExpr* const shortp = new AstSel{
                    nodep->fileline(), new AstVarRef{nodep->fileline(), readp, VAccess::READ}, 0,
                    remainder};
                AstNodeExpr* const fullp = new AstSel{
                    nodep->fileline(), new AstVarRef{nodep->fileline(), readp, VAccess::READ},
                    remainder, readp->width() - remainder};
                nodep->lhsp(fullp);
                nodep->dtypeFrom(fullp);
                VNRelinker relinker;
                nodep->unlinkFrBack(&relinker);
                relinker.relink(new AstConcat{nodep->fileline(), shortp, nodep});
            }
        } else {
            nodep->replaceWith(fromp);
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
        }
    }
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

    // CONSTRUCTORS
    TristateStreamReadVisitor(AstNodeModule* const modp, int& unique)
        : m_modp{modp}
        , m_unique{unique} {}

public:
    // METHODS
    static void apply(AstNodeExpr* const nodep, AstNodeModule* const modp, int& unique) {
        TristateStreamReadVisitor visitor{modp, unique};
        visitor.iterateAndNextNull(nodep);
    }
};

// Given a node, flip variable references from LValue to RValue (i.e. make it an input).
// See also V3LinkLValue::linkLValueSet.
class TristatePinVisitor final : public TristateBaseVisitor {
    TristateGraph& m_tgraph;  // Tristate graph being updated
    const bool m_lvalue;  // Flip to be an LVALUE
    // VISITORS
    // AstNodeVarRef, not just AstVarRef: a cross-hierarchy pin expression into an
    // interface (.pin(iface.net)) is an AstVarXRef and needs the same access flip.
    void visit(AstNodeVarRef* nodep) override {
        UASSERT_OBJ(!nodep->access().isRW(), nodep, "Tristate unexpected on R/W access flip");
        if (m_lvalue && !nodep->access().isWriteOrRW()) {
            UINFO(9, "  Flip-to-LValue " << nodep);
            nodep->access(VAccess::WRITE);
        } else if (!m_lvalue && !nodep->access().isReadOnly()) {
            UINFO(9, "  Flip-to-RValue " << nodep);
            nodep->access(VAccess::READ);
            // Mark the ex-output as tristated
            UINFO(9, "  setTristate-subpin " << nodep->varp());
            m_tgraph.setTristate(nodep->varp());
        }
    }
    void visit(AstArraySel* nodep) override {
        // Doesn't work because we'd set lvalue on the array index's var
        UASSERT_OBJ(!m_lvalue, nodep, "ArraySel conversion to output, under tristate node");
        iterateChildren(nodep);
    }
    void visit(AstSliceSel* nodep) override {
        // Doesn't work because we'd set lvalue on the array index's var
        UASSERT_OBJ(!m_lvalue, nodep, "SliceSel conversion to output, under tristate node");
        iterateChildren(nodep);
    }
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    TristatePinVisitor(AstNode* nodep, TristateGraph& tgraph, bool lvalue)
        : m_tgraph(tgraph)  // Need () or GCC 4.8 false warning
        , m_lvalue{lvalue} {
        iterate(nodep);
    }
    ~TristatePinVisitor() override = default;
};

//######################################################################
// Finds the module declaring each variable, the innermost one above it

class TristateOwnerVisitor final : public VNVisitorConst {
    // STATE
    std::unordered_map<const AstVar*, AstNodeModule*>& m_ownerps;  // Variable -> its module
    AstNodeModule* m_modp = nullptr;  // Current module

    // VISITORS
    void visit(AstNodeModule* nodep) override {
        VL_RESTORER(m_modp);
        m_modp = nodep;
        iterateChildrenConst(nodep);
    }
    void visit(AstVar* nodep) override { m_ownerps.emplace(nodep, m_modp); }
    void visit(AstNodeExpr*) override {}  // Declares no variable
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    // CONSTRUCTORS
    TristateOwnerVisitor(AstNetlist* netlistp,
                         std::unordered_map<const AstVar*, AstNodeModule*>& ownerps)
        : m_ownerps{ownerps} {
        iterateConst(netlistp);
    }
};

//######################################################################

class TristateVisitor final : public TristateBaseVisitor {
    // NODE STATE
    //   *::user1p              -> pointer to output enable __en expressions
    //   *::user2               -> int - visit and diagnostic flags, see U2_ enum
    //   AstVar::user3p         -> See AuxAstVar via m_varAux
    //   AstNodeModule::user3p  -> PortAlias vector via m_modPortAliases
    // See TristateGraph:
    //   AstVar::user4p         -> TristateVertex* for variable being built
    //   AstStmt::user4p        -> TristateVertex* for this statement
    const VNUser1InUse m_inuser1;
    const VNUser2InUse m_inuser2;
    const VNUser3InUse m_inuser3;
    const VNUser4InUse m_inuser4;

    struct AuxAstVar final {
        AstPull* pullp = nullptr;  // pullup/pulldown direction (whole variable)
        AstVar* outVarp = nullptr;  // output __out var
        bool ifaceTristate = false;  // Interface var known to be tristate (set when the
                                     // interface module is processed). Lets a module that
                                     // drives this var across hierarchy with a plain (non-Z)
                                     // assign be recognised as a tristate contributor even
                                     // though that module's own graph has no Z on the net.
        std::map<int, int> bitPulls;  // Per-bit pull: bit_index -> direction (1=up, 0=down)
    };

    VNUser3Allocator<AstVar, AuxAstVar> m_varAux;
    std::unordered_map<const AstVar*, AstNodeModule*> m_varOwnerps;  // Module declaring each var

    // TYPES
    struct ArraySelection final {
        AstNodeExpr* m_selectp = nullptr;  // Outermost unpacked selection, if fixed and partial
        std::vector<uint32_t> m_indices;  // Fixed indices of dimensions removed by element selects
        uint32_t m_offset = 0;  // Offset into the first remaining dimension for a slice
    };
    struct RefStrength final {
        AstNodeVarRef* m_varrefp;  // Variable reference this strength/enable info was found on
        AstNodeAssign* m_assignp;  // Assignment containing m_varrefp
        const AstNodeProcedure* m_procedurep;  // Process containing m_assignp, if procedural
        AstNodeExpr* m_enLhsp;  // Procedural enable LHS with same footprint as m_varrefp
        AstNodeVarRef* m_enVarrefp;  // Variable reference within m_enLhsp to retarget
        AstNodeExpr* m_enRhsp;  // Procedural enable value matching m_enLhsp
        VStrength m_strength;  // Drive strength of the assignment/procedural write
        AstDelay* m_delayp;  // Explicit delay on the continuous assignment
        ArraySelection m_selection;  // Fixed unpacked LHS footprint of a continuous driver
        RefStrength(AstNodeVarRef* varrefp, AstNodeAssign* assignp,
                    const AstNodeProcedure* procedurep, AstNodeExpr* enLhsp,
                    AstNodeVarRef* enVarrefp, AstNodeExpr* enRhsp, VStrength strength,
                    AstDelay* delayp)
            : m_varrefp{varrefp}
            , m_assignp{assignp}
            , m_procedurep{procedurep}
            , m_enLhsp{enLhsp}
            , m_enVarrefp{enVarrefp}
            , m_enRhsp{enRhsp}
            , m_strength{strength}
            , m_delayp{delayp} {}
    };
    struct PortAlias final {
        AstVar* m_port1p = nullptr;  // Canonical module inout port variable
        AstVar* m_port2p = nullptr;  // Aliased module inout port variable
        int m_lsb1 = 0;  // LSB bit offset within m_port1p
        int m_lsb2 = 0;  // LSB bit offset within m_port2p
        int m_width = 0;  // Aliased slice width in bits
    };
    struct SlicePiece final {
        AstVar* m_varp = nullptr;  // Target variable for this bit slice
        int m_lsb = 0;  // LSB bit offset within m_varp
        int m_width = 0;  // Slice width in bits
    };
    struct SlicePair final {
        AstAlias* m_aliasp = nullptr;  // Source AstAlias, or nullptr for child port aliases
        SlicePiece m_a;  // First aligned variable slice
        SlicePiece m_b;  // Second aligned variable slice
    };
    struct AliasMapping final {
        SlicePiece m_local;  // Local variable slice being replaced
        SlicePiece m_canon;  // Canonical variable slice it maps to
    };
    struct CutEdge final {
        size_t m_dstVar;  // Destination variable index
        int m_srcLsb;  // Source slice LSB
        int m_srcEnd;  // Source slice exclusive MSB
        int m_dstLsb;  // Destination slice LSB
    };
    struct CutEdgeTree final {
        std::vector<CutEdge> m_edges;  // Edges sorted by m_srcLsb
        std::vector<int> m_maxEnd;  // Maximum m_srcEnd in subtree

        void buildNodeRecurse(size_t node, size_t l, size_t r) {
            if (l + 1 == r) {
                m_maxEnd[node] = m_edges[l].m_srcEnd;
                return;
            }
            const size_t mid = l + (r - l) / 2;
            buildNodeRecurse(node * 2, l, mid);
            buildNodeRecurse(node * 2 + 1, mid, r);
            m_maxEnd[node] = std::max(m_maxEnd[node * 2], m_maxEnd[node * 2 + 1]);
        }
        static bool cmpEdgeLsb(const CutEdge& a, const CutEdge& b) {
            return a.m_srcLsb < b.m_srcLsb;
        }
        void build() {
            UASSERT(!m_edges.empty(), "Empty cut edge tree");
            std::stable_sort(m_edges.begin(), m_edges.end(), cmpEdgeLsb);
            m_maxEnd.resize(4 * m_edges.size());
            buildNodeRecurse(1, 0, m_edges.size());
        }
        void propagateNodeRecurse(size_t node, size_t l, size_t r, int pos,
                                  std::vector<std::set<int>>& cuts,
                                  std::vector<std::pair<size_t, int>>& worklist) const {
            if (m_edges[l].m_srcLsb >= pos || m_maxEnd[node] <= pos) return;
            if (l + 1 == r) {
                const CutEdge& edge = m_edges[l];
                const int dstPos = edge.m_dstLsb + (pos - edge.m_srcLsb);
                if (cuts[edge.m_dstVar].emplace(dstPos).second) {
                    worklist.emplace_back(edge.m_dstVar, dstPos);
                }
                return;
            }
            const size_t mid = l + (r - l) / 2;
            propagateNodeRecurse(node * 2, l, mid, pos, cuts, worklist);
            propagateNodeRecurse(node * 2 + 1, mid, r, pos, cuts, worklist);
        }
        void propagate(int pos, std::vector<std::set<int>>& cuts,
                       std::vector<std::pair<size_t, int>>& worklist) const {
            propagateNodeRecurse(1, 0, m_edges.size(), pos, cuts, worklist);
        }
    };
    struct LhsProjection final {
        AstNodeExpr* m_lhsp;  // LHS giving the enable assign
        AstNodeVarRef* m_varrefp;  // Variable reference within m_lhsp to retarget to enable var
        AstNodeExpr* m_enp;  // Procedural enable value to assign through m_lhsp
    };
    struct ProceduralEnable final {
        AstNodeExpr* m_lhsp;  // Enable LHS piece to concat onto the combined assignment LHS
        AstNodeExpr* m_rhsp;  // Enable value piece to concat onto the combined assignment RHS
    };
    struct ArrayDimension final {
        AstVar* m_indexp;  // Zero-based index into this unpacked dimension
        uint32_t m_elements;  // Number of elements in this dimension
    };
    struct ArrayResolution final {
        std::vector<ArrayDimension> m_dimensions;  // Unpacked dimensions from outermost inward
        AstNodeStmt* m_stmtsp = nullptr;  // Resolution of one packed element
        AstNodeStmt* m_strengthsp = nullptr;  // Full-array strength accumulation before resolution
    };
    struct TristateSignals final {
        AstVar* m_valuep;  // Data driven by a driver or strength group
        AstVar* m_enablep;  // Driven-bit mask
    };
    using RefStrengthVec = std::vector<RefStrength>;
    using VarMap = std::map<AstVar*, RefStrengthVec*>;
    using Assigns = std::vector<AstAssignW*>;
    using VarToAssignsMap = std::map<AstVar*, Assigns>;
    using AssignEnableMap = std::map<AstNodeAssign*, AstNodeExpr*>;
    using ProceduralEnableMap = std::map<AstNodeAssign*, std::vector<ProceduralEnable>>;
    enum : uint8_t {
        U2_GRAPHING = 1,  // bit[0] if did m_graphing visit
        U2_NONGRAPH = 2,  // bit[1] if did !m_graphing visit
        U2_BOTH = 3,  // Both visit bits set
        U2_PULL_UNSUPPORTED = 4  // Pull propagation already diagnosed this node
    };

    // MEMBERS
    bool m_graphing = false;  // Major mode - creating graph
    //
    AstNodeModule* m_modp = nullptr;  // Current module
    AstCell* m_cellp = nullptr;  // current cell
    VarMap m_lhsmap;  // Tristate left-hand-side driver map
    VarToAssignsMap m_assigns;  // Assigns in current module
    AssignEnableMap m_assignEnps;  // Raw enable expression for each procedural assignment
    ProceduralEnableMap m_proceduralEnables;  // Enable updates to merge into assignments
    int m_unique = 0;
    bool m_alhs = false;  // On LHS of assignment
    bool m_inAlias = false;  // Inside alias statement
    bool m_processedIfaces = false;  // Interface modules already processed (interfaces-first pass)
    VStrength m_currentStrength = VStrength::STRONG;  // Current strength of assignment,
                                                      // Used only on LHS of assignment
    AstDelay* m_currentDelayp = nullptr;  // Delay of assignment currently collecting LHS drivers
    const AstNode* m_logicp = nullptr;  // Current logic being built
    AstNodeAssign* m_assignp = nullptr;  // Current assignment
    AstNodeStmt* m_rhsSamplesp
        = nullptr;  // Indices and conditions shared by data and enable expressions
    const ArraySelection* m_arraySelectionp = nullptr;  // Fixed unpacked selection on current LHS
    const AstNodeProcedure* m_procedurep = nullptr;  // Current procedural process
    TristateGraph m_tgraph;  // Logic graph
    // Map: interface AstVar* -> list of per-module (enVarp, outVarp) contribution pairs
    std::map<AstVar*, std::vector<std::pair<AstVar*, AstVar*>>> m_ifaceContribs;
    // Propagated child port-to-port alias slices, keyed by child module
    VNUser3Allocator<AstNodeModule, std::vector<PortAlias>> m_modPortAliases;
    // Ordered aliased variables and their canonical slice mappings in current module
    std::vector<std::pair<AstVar*, std::vector<AliasMapping>>> m_aliasEntries;
    std::unordered_map<const AstVar*, size_t> m_aliasMap;  // Index in m_aliasEntries
    std::unordered_map<const AstVar*, AstVarRef*>
        m_aliasTriLhs;  // Emitted tristate assign LHS for aliased non-IO nets
    std::unordered_set<const AstVar*> m_allAliasedVars;  // Rewritten vars across modules

    // STATS
    VDouble0 m_statTriSigs;  // stat tracking

    // METHODS
    string dbgState() const {
        string o = (m_graphing ? " gr " : " ng ");
        if (m_alhs) o += "alhs ";
        return o;
    }
    void modAddStmtp(AstNode* nodep, AstNode* newp) {
        if (!m_modp) {
            nodep->v3warn(E_UNSUPPORTED,
                          "Unsupported: Creating tristate signal not underneath a module: "
                              << nodep->prettyNameQ());
        } else {
            m_modp->addStmtsp(newp);
        }
    }
    void associateLogic(AstNode* fromp, AstNode* top) {
        if (m_logicp) m_tgraph.associate(fromp, top);
    }
    static AstNodeExpr* newAllZerosOrOnes(AstNode* const nodep, const bool ones) {
        if (const AstUnpackArrayDType* const arrayp
            = VN_CAST(nodep->dtypep()->skipRefp(), UnpackArrayDType)) {
            return new AstConsArray{nodep->fileline(), nodep->dtypep(),
                                    newAllZerosOrOnes(arrayp->subDTypep(), ones)};
        }
        V3Number num{nodep, nodep->width()};
        if (ones) num.setAllBits1();
        AstConst* const newp = new AstConst{nodep->fileline(), num};
        return newp;
    }
    static AstSliceSel* newSliceSelect(const AstSliceSel* const slicep, AstNodeExpr* const fromp) {
        AstSliceSel* const newp = new AstSliceSel{slicep->fileline(), fromp, slicep->declRange()};
        newp->dtypeFrom(slicep);
        return newp;
    }
    AstVar* newTristateTemp(FileLine* const fl, AstNodeDType* const dtypep) {
        AstVar* const varp = new AstVar{fl, VVarType::MODULETEMP,
                                        "__VtriTemp" + std::to_string(m_unique++), dtypep};
        varp->setDfgTriLowered();
        m_modp->addStmtsp(varp);
        return varp;
    }
    AstVarRef* newArrayDeposit(AstVar* const varp, AstAssign* const selectedp) {
        FileLine* const fl = varp->fileline();
        // Clear the enable outside the selected element or slice on every evaluation.
        AstAssign* const clearp = new AstAssign{fl, new AstVarRef{fl, varp, VAccess::WRITE},
                                                newAllZerosOrOnes(varp, false)};
        clearp->user2Or(U2_BOTH);
        selectedp->user2Or(U2_BOTH);
        clearp->addNext(selectedp);
        m_modp->addStmtsp(new AstAlways{fl, VAlwaysKwd::ALWAYS_COMB, nullptr, clearp});
        return new AstVarRef{fl, varp, VAccess::READ};
    }
    AstNodeExpr* materializeArrayOperand(AstNodeExpr* const operandp) {
        if (!VN_IS(operandp, ConsArray)) return operandp;
        // Array constructors need storage before they can be used as a selection base.
        FileLine* const fl = operandp->fileline();
        AstVar* const varp = newTristateTemp(fl, operandp->dtypep());
        AstAssignW* const assp
            = new AstAssignW{fl, new AstVarRef{fl, varp, VAccess::WRITE}, operandp};
        assp->user2Or(U2_BOTH);
        m_modp->addStmtsp(new AstAlways{assp});
        return new AstVarRef{fl, varp, VAccess::READ};
    }
    static AstNodeExpr* newTristateElementRef(FileLine* const fl, AstVar* const varp,
                                              const VAccess access,
                                              const ArrayResolution& resolution,
                                              const ArraySelection* const selectionp = nullptr) {
        AstNodeExpr* refp = new AstVarRef{fl, varp, access};
        uint32_t offset = 0;
        if (selectionp) {
            for (const uint32_t index : selectionp->m_indices) {
                refp = new AstArraySel{fl, refp, new AstConst{fl, index}};
            }
            offset = selectionp->m_offset;
        }
        for (const ArrayDimension& dimension : resolution.m_dimensions) {
            AstNodeExpr* indexp = new AstVarRef{fl, dimension.m_indexp, VAccess::READ};
            if (offset) indexp = new AstAdd{fl, indexp, new AstConst{fl, offset}};
            refp = new AstArraySel{fl, refp, indexp};
            offset = 0;
        }
        return refp;
    }
    static AstNodeStmt* newTristateArrayLoops(FileLine* const fl,
                                              const ArrayResolution& resolution) {
        AstNodeStmt* stmtsp = resolution.m_stmtsp;
        for (auto it = resolution.m_dimensions.rbegin(); it != resolution.m_dimensions.rend();
             ++it) {
            AstVar* const indexp = it->m_indexp;
            AstAssign* const initp = new AstAssign{fl, new AstVarRef{fl, indexp, VAccess::WRITE},
                                                   new AstConst{fl, 0U}};
            initp->user2Or(U2_BOTH);
            AstLoop* const loopp = new AstLoop{fl};
            loopp->addStmtsp(
                new AstLoopTest{fl, loopp,
                                new AstLt{fl, new AstVarRef{fl, indexp, VAccess::READ},
                                          new AstConst{fl, it->m_elements}}});
            loopp->addStmtsp(stmtsp);
            AstAssign* const incp = new AstAssign{
                fl, new AstVarRef{fl, indexp, VAccess::WRITE},
                new AstAdd{fl, new AstVarRef{fl, indexp, VAccess::READ}, new AstConst{fl, 1U}}};
            incp->user2Or(U2_BOTH);
            loopp->addStmtsp(incp);
            stmtsp = AstNode::addNext<AstNodeStmt>(initp, loopp);
        }
        return stmtsp;
    }
    static AstAssign* newTristateAssign(AstNodeExpr* const lhsp, AstNodeExpr* const rhsp) {
        AstAssign* const assp = new AstAssign{lhsp->fileline(), lhsp, rhsp};
        assp->user2Or(U2_BOTH);
        return assp;
    }
    void addTristateResolutionAssign(AstNodeExpr* const lhsp, AstNodeExpr* const rhsp,
                                     ArrayResolution& resolution) {
        FileLine* const fl = lhsp->fileline();
        if (resolution.m_dimensions.empty()) {
            AstAssignW* const assp = new AstAssignW{fl, lhsp, rhsp};
            assp->user2Or(U2_BOTH);
            m_modp->addStmtsp(new AstAlways{assp});
        } else {
            resolution.m_stmtsp
                = AstNode::addNext(resolution.m_stmtsp, newTristateAssign(lhsp, rhsp));
        }
    }
    // Create AstVarXRef with inlinedDots copied from a source xref
    AstVarXRef* newVarXRef(FileLine* fl, AstVar* varp, const string& dotted, VAccess access,
                           const string& inlinedDots) {
        AstVarXRef* const xrefp = new AstVarXRef{fl, varp, dotted, access};
        xrefp->inlinedDots(inlinedDots);
        return xrefp;
    }
    // Check if a module accesses an interface through a modport, by looking up
    // the first component of the dotted path among the module's interface port vars.
    // No symbol table is available at V3Tristate time, so linear scan is required.
    AstModport* findModportForDotted(AstNodeModule* modp, const string& dottedPath) {
        if (dottedPath.empty()) return nullptr;
        const string firstComp = dottedPath.substr(0, dottedPath.find('.'));
        for (AstNode* const stmtp : modp->stmtspList()) {
            AstVar* const ivarp = VN_CAST(stmtp, Var);
            if (!ivarp || ivarp->name() != firstComp) continue;
            const AstIfaceRefDType* const ifaceDtp
                = VN_CAST(ivarp->dtypep()->skipRefp(), IfaceRefDType);
            if (ifaceDtp && ifaceDtp->modportp()) return ifaceDtp->modportp();
            break;
        }
        return nullptr;
    }
    static VVarType canonicalNetType(const AstVar* varp) {
        return varp->varType() == VVarType::TRIWIRE ? VVarType{VVarType::WIRE} : varp->varType();
    }
    static bool extractSliceRangeRecurse(AstNodeExpr* exprp, int lsb, int width,
                                         std::vector<SlicePiece>& outPieces,
                                         AstNodeExpr*& badNodep,
                                         const std::unordered_map<const AstVar*, size_t>* localVars
                                         = nullptr) {
        if (lsb >= 0 && width >= 0 && width <= exprp->width() - lsb) {
            if (AstVarRef* const refp = VN_CAST(exprp, VarRef)) {
                if (!localVars || (localVars->count(refp->varp()) && refp->varp()->isNet())) {
                    outPieces.push_back(SlicePiece{refp->varp(), lsb, width});
                    return true;
                }
            }
            if (const AstConcat* const concatp = VN_CAST(exprp, Concat)) {
                const int rhsW = concatp->rhsp()->width();
                const int end = lsb + width;
                bool ok = true;
                if (lsb < rhsW) {
                    const int takeR = std::min(end, rhsW) - lsb;
                    ok = extractSliceRangeRecurse(concatp->rhsp(), lsb, takeR, outPieces, badNodep,
                                                  localVars);
                }
                if (ok && end > rhsW) {
                    const int loL = std::max(lsb, rhsW);
                    ok = extractSliceRangeRecurse(concatp->lhsp(), loL - rhsW, end - loL,
                                                  outPieces, badNodep, localVars);
                }
                return ok;
            }
            if (AstSel* const selp = VN_CAST(exprp, Sel)) {
                const AstConst* const lsbp = VN_CAST(selp->lsbp(), Const);
                if (lsbp && !lsbp->num().isFourState()) {
                    const int selLsb = lsbp->toSInt();
                    if (selLsb >= 0 && selp->widthConst() <= selp->fromp()->width() - selLsb) {
                        return extractSliceRangeRecurse(selp->fromp(), selLsb + lsb, width,
                                                        outPieces, badNodep, localVars);
                    }
                }
            }
        }
        badNodep = exprp;
        return false;
    }
    static void appendAlignedSlicePairs(const std::vector<SlicePiece>& a,
                                        const std::vector<SlicePiece>& b, AstAlias* aliasp,
                                        std::vector<SlicePair>& out) {
        size_t ia = 0;
        size_t ib = 0;
        int offA = 0;
        int offB = 0;
        while (ia < a.size() && ib < b.size()) {
            const int step = std::min(a[ia].m_width - offA, b[ib].m_width - offB);
            out.push_back(SlicePair{aliasp, SlicePiece{a[ia].m_varp, a[ia].m_lsb + offA, step},
                                    SlicePiece{b[ib].m_varp, b[ib].m_lsb + offB, step}});
            offA += step;
            offB += step;
            if (offA == a[ia].m_width) {
                ++ia;
                offA = 0;
            }
            if (offB == b[ib].m_width) {
                ++ib;
                offB = 0;
            }
        }
        UASSERT(ia == a.size(), "Left alias slice width mismatch");
        UASSERT(ib == b.size(), "Right alias slice width mismatch");
    }
    static void warnBadPortAliasExpr(AstNodeExpr* badNodep) {
        UASSERT(badNodep, "Missing bad node for port alias warning");
        badNodep->v3warn(E_UNSUPPORTED,
                         "Unsupported: Aliased port connected to " << badNodep->prettyTypeNameQ());
    }
    static AstNodeExpr* makeSliceExpr(FileLine* fl, const SlicePiece& p, VAccess access) {
        AstVarRef* const refp = new AstVarRef{fl, p.m_varp, access};
        if (p.m_lsb == 0 && p.m_width == p.m_varp->width()) return refp;
        return new AstSel{fl, refp, new AstConst{fl, static_cast<uint32_t>(p.m_lsb)}, p.m_width};
    }
    static bool cmpAliasEnd(int pos, const AliasMapping& m) {
        return pos < m.m_local.m_lsb + m.m_local.m_width;
    }
    AstNodeExpr* buildCanonicalExpr(FileLine* fl, AstVar* varp, int lsb, int width,
                                    VAccess access) const {
        const auto it = m_aliasMap.find(varp);
        UASSERT_OBJ(it != m_aliasMap.end(), varp, "Missing alias map entry");
        const std::vector<AliasMapping>& mappings = m_aliasEntries[it->second].second;
        std::vector<SlicePiece> pieces;
        const int end = lsb + width;
        auto mit = std::upper_bound(mappings.begin(), mappings.end(), lsb, cmpAliasEnd);
        for (; mit != mappings.end() && mit->m_local.m_lsb < end; ++mit) {
            const int mEnd = mit->m_local.m_lsb + mit->m_local.m_width;
            const int lo = std::max(mit->m_local.m_lsb, lsb);
            const int len = std::min(mEnd, end) - lo;
            const int canonLsb = mit->m_canon.m_lsb + (lo - mit->m_local.m_lsb);
            pieces.push_back(SlicePiece{mit->m_canon.m_varp, canonLsb, len});
        }
        if (pieces.size() == 1 && pieces[0].m_varp == varp && pieces[0].m_lsb == lsb) {
            UASSERT_OBJ(pieces[0].m_width == width, varp, "Canonical slice width mismatch");
            return nullptr;
        }
        AstNodeExpr* resultp = nullptr;
        for (const SlicePiece& piece : pieces) {
            AstNodeExpr* const partp = makeSliceExpr(fl, piece, access);
            resultp
                = resultp ? static_cast<AstNodeExpr*>(new AstConcat{fl, partp, resultp}) : partp;
        }
        return resultp;
    }
    //######################################################################
    // Rewrite local references of lowered slice, concat, and port aliases
    // to their canonical variable slices, splitting concatenated pulls.
    class TristateAliasRewriteVisitor final : public VNVisitor {
        TristateVisitor& m_tri;  // Owning TristateVisitor with alias mappings

        void visit(AstSel* nodep) override {
            const AstVarRef* const refp = VN_CAST(nodep->fromp(), VarRef);
            const AstConst* const lsbp = VN_CAST(nodep->lsbp(), Const);
            if (!refp || !lsbp || lsbp->num().isFourState()
                || !m_tri.m_aliasMap.count(refp->varp()) || lsbp->toSInt() < 0
                || nodep->widthConst() > refp->varp()->width() - lsbp->toSInt()) {
                iterateChildren(nodep);
                return;
            }
            AstNodeExpr* const newp
                = m_tri.buildCanonicalExpr(nodep->fileline(), refp->varp(), lsbp->toSInt(),
                                           nodep->widthConst(), refp->access());
            if (!newp) return;
            if (refp->access().isReadOnly()) newp->dtypeFrom(nodep);
            nodep->replaceWith(newp);
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
        }
        void visit(AstVarRef* nodep) override {
            if (!m_tri.m_aliasMap.count(nodep->varp())) return;
            AstNodeExpr* const newp = m_tri.buildCanonicalExpr(
                nodep->fileline(), nodep->varp(), 0, nodep->varp()->width(), nodep->access());
            if (nodep->access().isReadOnly()) newp->dtypeFrom(nodep);
            nodep->replaceWith(newp);
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
        }
        void splitPullConcatRecurse(AstPull* pullp, AstNodeExpr* lhsp, int dir) {
            if (AstConcat* const concatp = VN_CAST(lhsp, Concat)) {
                AstNodeExpr* const lExprp = concatp->lhsp()->unlinkFrBack();
                AstNodeExpr* const rExprp = concatp->rhsp()->unlinkFrBack();
                splitPullConcatRecurse(pullp, lExprp, dir);
                splitPullConcatRecurse(pullp, rExprp, dir);
                VL_DO_DANGLING(pushDeletep(concatp), concatp);
                return;
            }
            pullp->addNextHere(new AstPull{pullp->fileline(), lhsp, dir != 0});
        }
        void visit(AstPull* nodep) override {
            iterateChildren(nodep);
            if (!VN_IS(nodep->lhsp(), Concat)) return;
            AstNodeExpr* const lhsp = nodep->lhsp()->unlinkFrBack();
            splitPullConcatRecurse(nodep, lhsp, nodep->direction());
            VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
        }
        void visit(AstRtmdVar* nodep) override {
            AstVarRef* const refp = nodep->refp();
            if (!refp || !m_tri.m_aliasMap.count(refp->varp())) return;
            AstNodeExpr* newp = m_tri.buildCanonicalExpr(refp->fileline(), refp->varp(), 0,
                                                         refp->varp()->width(), refp->access());
            newp->dtypeFrom(refp);
            // Must reference a whole variable
            if (!VN_IS(newp, VarRef)) {
                FileLine* const flp = refp->fileline();
                AstVar* const tempp = new AstVar{flp, VVarType::MODULETEMP,
                                                 "__Valias__" + refp->name(), refp->dtypep()};
                refp->varp()->addNextHere(tempp);
                AstAssignW* const assignp
                    = new AstAssignW{flp, new AstVarRef{flp, tempp, VAccess::WRITE}, newp};
                tempp->addNextHere(new AstAlways{assignp});
                newp = new AstVarRef{flp, tempp, VAccess::READ};
            }
            refp->replaceWith(newp);
            VL_DO_DANGLING(pushDeletep(refp), refp);
        }
        void visit(AstNode* nodep) override { iterateChildren(nodep); }

    public:
        TristateAliasRewriteVisitor(TristateVisitor& tri, AstNodeModule* modp)
            : m_tri{tri} {
            iterate(modp);
        }
    };
    //######################################################################
    // Report hierarchical references in any direction to alias-rewritten nets.
    class TristateAliasXRefCheckVisitor final : public VNVisitorConst {
        const std::unordered_set<const AstVar*>& m_aliasedVars;  // Rewritten alias vars

        void visit(AstVarXRef* nodep) override {
            if (m_aliasedVars.count(nodep->varp())) {
                nodep->v3warn(E_UNSUPPORTED, "Unsupported: Hierarchical reference to aliased net: "
                                                 << nodep->prettyNameQ());
            }
        }
        void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

    public:
        TristateAliasXRefCheckVisitor(const std::unordered_set<const AstVar*>& aliasedVars,
                                      AstNetlist* netlistp)
            : m_aliasedVars{aliasedVars} {
            iterateConst(netlistp);
        }
    };
    static void validateAliasPairs(const std::vector<SlicePair>& aliasPairs) {
        if (aliasPairs.empty()) return;
        struct OffsetPairKey final {
            size_t m_idLo;  // Lower deterministic variable ID
            size_t m_idHi;  // Higher deterministic variable ID
            int m_offset;  // lsbHi - lsbLo along aligned bit pairs
            bool operator==(const OffsetPairKey& o) const {
                return m_idLo == o.m_idLo && m_idHi == o.m_idHi && m_offset == o.m_offset;
            }
        };
        struct OffsetPairHash final {
            size_t operator()(const OffsetPairKey& k) const {
                static constexpr size_t HASH_MIX = 0x9e3779b9;
                size_t h = std::hash<size_t>{}(k.m_idLo);
                h ^= std::hash<size_t>{}(k.m_idHi) + HASH_MIX + (h << 6) + (h >> 2);
                h ^= std::hash<int>{}(k.m_offset) + HASH_MIX + (h << 6) + (h >> 2);
                return h;
            }
        };
        std::unordered_map<const AstVar*, size_t> varIds;
        std::unordered_map<OffsetPairKey, std::map<int, int>, OffsetPairHash> seenIntervals;
        std::unordered_set<const AstAlias*> reportedType;
        std::unordered_set<const AstAlias*> reportedDup;
        for (const SlicePair& sp : aliasPairs) {
            UASSERT_OBJ(sp.m_aliasp, sp.m_a.m_varp, "Missing source alias node");
            const VVarType typeA = canonicalNetType(sp.m_a.m_varp);
            const VVarType typeB = canonicalNetType(sp.m_b.m_varp);
            if (typeA != typeB) {
                if (reportedType.emplace(sp.m_aliasp).second) {
                    sp.m_aliasp->v3error("Incompatible net types used for net alias"
                                         " (IEEE 1800-2023 10.11): '"
                                         << VString::downcase(typeA.ascii()) << "' and '"
                                         << VString::downcase(typeB.ascii()) << "'.");
                }
                continue;
            }
            const size_t idA = varIds.emplace(sp.m_a.m_varp, varIds.size()).first->second;
            const size_t idB = varIds.emplace(sp.m_b.m_varp, varIds.size()).first->second;
            size_t idLo = idA;
            size_t idHi = idB;
            int lsbLo = sp.m_a.m_lsb;
            int lsbHi = sp.m_b.m_lsb;
            if (idB < idA || (idB == idA && sp.m_b.m_lsb < sp.m_a.m_lsb)) {
                idLo = idB;
                idHi = idA;
                lsbLo = sp.m_b.m_lsb;
                lsbHi = sp.m_a.m_lsb;
            }
            bool isDup = (idLo == idHi && lsbLo == lsbHi);
            if (!isDup) {
                std::map<int, int>& intervals
                    = seenIntervals[OffsetPairKey{idLo, idHi, lsbHi - lsbLo}];
                int lo = lsbLo;
                int hi = lsbLo + sp.m_a.m_width;
                auto it = intervals.upper_bound(lo);
                isDup = (it != intervals.begin() && std::prev(it)->second > lo)
                        || (it != intervals.end() && it->first < hi);
                if (it != intervals.begin()) {
                    const auto prev = std::prev(it);
                    if (prev->second >= lo) {
                        lo = prev->first;
                        hi = std::max(hi, prev->second);
                        intervals.erase(prev);
                    }
                }
                while (it != intervals.end() && it->first <= hi) {
                    hi = std::max(hi, it->second);
                    it = intervals.erase(it);
                }
                intervals.emplace_hint(it, lo, hi);
            }
            if (isDup && reportedDup.emplace(sp.m_aliasp).second) {
                sp.m_aliasp->v3error("Alias is specified more than once (IEEE 1800-2023 10.11): "
                                     << sp.m_a.m_varp->prettyNameQ());
            }
        }
    }
    void collectCellAliasPairs(const std::vector<AstCell*>& cells,
                               std::unordered_map<const AstVar*, size_t>& declRank,
                               size_t& nextRank, std::vector<SlicePair>& slicePairs) {
        for (AstCell* const cellp : cells) {
            UASSERT_OBJ(!cellp->rangep(), cellp, "Arrayed cell should be expanded in V3Param");
            std::unordered_map<const AstVar*, AstPin*> pinByPort;
            for (AstPin* const pinp : cellp->pinspList()) {
                if (pinp->modVarp()) pinByPort.emplace(pinp->modVarp(), pinp);
            }
            std::unordered_map<AstPin*, int> mergedBits;
            std::vector<AstPin*> deletePins;
            for (const PortAlias& pa : m_modPortAliases(cellp->modp())) {
                const auto it2 = pinByPort.find(pa.m_port2p);
                AstPin* const pin2p = it2 != pinByPort.end() ? it2->second : nullptr;
                if (!pin2p || !pin2p->exprp()) continue;
                std::vector<SlicePiece> pieces1;
                std::vector<SlicePiece> pieces2;
                AstNodeExpr* badNodep = nullptr;
                const bool ok2
                    = extractSliceRangeRecurse(VN_AS(pin2p->exprp(), NodeExpr), pa.m_lsb2,
                                               pa.m_width, pieces2, badNodep, &declRank);
                const auto it1 = pinByPort.find(pa.m_port1p);
                AstPin* const pin1p = it1 != pinByPort.end() ? it1->second : nullptr;
                UASSERT_OBJ(pin1p, cellp, "Missing linked pin for aliased port");
                if (ok2 && !pin1p->exprp()) {
                    AstVar* const ucVarp = getCreateUnconnVarp(pin1p, pa.m_port1p->dtypep(),
                                                               pa.m_port1p->varType());
                    declRank.emplace(ucVarp, nextRank++);
                    const VAccess acc = pa.m_port1p->declDirection().isWritable() ? VAccess::WRITE
                                                                                  : VAccess::READ;
                    pin1p->exprp(new AstVarRef{pin1p->fileline(), ucVarp, acc});
                }
                if (!ok2
                    || !extractSliceRangeRecurse(VN_AS(pin1p->exprp(), NodeExpr), pa.m_lsb1,
                                                 pa.m_width, pieces1, badNodep, &declRank)) {
                    warnBadPortAliasExpr(badNodep);
                    continue;
                }
                std::vector<SlicePair> portPairs;
                appendAlignedSlicePairs(pieces1, pieces2, nullptr, portPairs);
                bool typeMismatch = false;
                for (const SlicePair& sp : portPairs) {
                    const VVarType typeA = canonicalNetType(sp.m_a.m_varp);
                    const VVarType typeB = canonicalNetType(sp.m_b.m_varp);
                    if (typeA != typeB) {
                        pin2p->v3warn(
                            E_UNSUPPORTED,
                            "Unsupported: Aliased ports connected to incompatible net types '"
                                << VString::downcase(typeA.ascii()) << "' and '"
                                << VString::downcase(typeB.ascii()) << "'");
                        typeMismatch = true;
                        break;
                    }
                }
                if (typeMismatch) continue;
                slicePairs.insert(slicePairs.end(), portPairs.begin(), portPairs.end());
                if ((mergedBits[pin2p] += pa.m_width) == pin2p->modVarp()->width()) {
                    deletePins.push_back(pin2p);
                }
            }
            for (AstPin* const pinp : deletePins) {
                VL_DO_DANGLING(pushDeletep(pinp->unlinkFrBack()), pinp);
            }
        }
    }
    static std::vector<std::vector<int>>
    computeAliasCutSegments(const std::vector<AstVar*>& vars,
                            const std::unordered_map<const AstVar*, size_t>& varToIdx,
                            const std::vector<SlicePair>& slicePairs) {
        const size_t numVars = vars.size();
        std::vector<CutEdgeTree> edgeTrees(numVars);
        std::vector<std::set<int>> cuts(numVars);
        std::vector<std::pair<size_t, int>> worklist;
        for (size_t v = 0; v < numVars; ++v) {
            cuts[v].emplace(0);
            cuts[v].emplace(vars[v]->width());
        }
        const auto addSliceCuts = [&](const SlicePiece& sp, size_t v) {
            if (cuts[v].emplace(sp.m_lsb).second) worklist.emplace_back(v, sp.m_lsb);
            const int end = sp.m_lsb + sp.m_width;
            if (cuts[v].emplace(end).second) worklist.emplace_back(v, end);
        };
        for (const SlicePair& sp : slicePairs) {
            const size_t idxA = varToIdx.at(sp.m_a.m_varp);
            const size_t idxB = varToIdx.at(sp.m_b.m_varp);
            edgeTrees[idxA].m_edges.push_back(
                CutEdge{idxB, sp.m_a.m_lsb, sp.m_a.m_lsb + sp.m_a.m_width, sp.m_b.m_lsb});
            edgeTrees[idxB].m_edges.push_back(
                CutEdge{idxA, sp.m_b.m_lsb, sp.m_b.m_lsb + sp.m_b.m_width, sp.m_a.m_lsb});
            addSliceCuts(sp.m_a, idxA);
            addSliceCuts(sp.m_b, idxB);
        }
        for (CutEdgeTree& tree : edgeTrees) tree.build();
        for (size_t wi = 0; wi < worklist.size(); ++wi) {
            const size_t v = worklist[wi].first;
            const int pos = worklist[wi].second;
            edgeTrees[v].propagate(pos, cuts, worklist);
        }
        std::vector<std::vector<int>> cutVec(numVars);
        for (size_t v = 0; v < numVars; ++v) {
            cutVec[v].assign(cuts[v].begin(), cuts[v].end());
            UASSERT_OBJ(cutVec[v].size() >= 2, vars[v], "Aliased variable has no segments");
        }
        return cutVec;
    }
    void solveAliasCanonicals(AstNodeModule* modp, const std::vector<SlicePair>& slicePairs,
                              const std::unordered_map<const AstVar*, size_t>& declRank) {
        if (slicePairs.empty()) return;
        std::vector<AstVar*> vars;
        std::unordered_map<const AstVar*, size_t> varToIdx;
        const auto addVar = [&](AstVar* varp) {
            const auto empl = varToIdx.emplace(varp, vars.size());
            if (empl.second) {
                UASSERT_OBJ(declRank.count(varp), varp, "Aliased var missing declaration rank");
                vars.push_back(varp);
            }
        };
        for (const SlicePair& sp : slicePairs) {
            addVar(sp.m_a.m_varp);
            addVar(sp.m_b.m_varp);
        }
        const std::vector<std::vector<int>> cutVec
            = computeAliasCutSegments(vars, varToIdx, slicePairs);
        const size_t numVars = vars.size();
        std::vector<size_t> varSegBase(numVars);
        size_t totalSegs = 0;
        for (size_t v = 0; v < numVars; ++v) {
            varSegBase[v] = totalSegs;
            totalSegs += cutVec[v].size() - 1;
        }
        std::vector<size_t> ufParent(totalSegs);
        std::vector<AstVar*> segVar(totalSegs);
        std::vector<int> segLsb(totalSegs);
        std::vector<int> segWidth(totalSegs);
        for (size_t v = 0; v < numVars; ++v) {
            const std::vector<int>& cv = cutVec[v];
            const size_t base = varSegBase[v];
            for (size_t s = 0; s + 1 < cv.size(); ++s) {
                const size_t id = base + s;
                ufParent[id] = id;
                segVar[id] = vars[v];
                segLsb[id] = cv[s];
                segWidth[id] = cv[s + 1] - cv[s];
            }
        }
        const auto ufFind = [&](size_t x) {
            while (ufParent[x] != x) x = ufParent[x] = ufParent[ufParent[x]];
            return x;
        };
        for (const SlicePair& sp : slicePairs) {
            const size_t idxA = varToIdx.at(sp.m_a.m_varp);
            const size_t idxB = varToIdx.at(sp.m_b.m_varp);
            const std::vector<int>& cvA = cutVec[idxA];
            const std::vector<int>& cvB = cutVec[idxB];
            const auto itA = std::lower_bound(cvA.begin(), cvA.end(), sp.m_a.m_lsb);
            const auto itB = std::lower_bound(cvB.begin(), cvB.end(), sp.m_b.m_lsb);
            UASSERT_OBJ(itA != cvA.end(), sp.m_a.m_varp, "Missing cut for left alias slice LSB");
            UASSERT_OBJ(*itA == sp.m_a.m_lsb, sp.m_a.m_varp,
                        "Unaligned cut for left alias slice LSB");
            UASSERT_OBJ(itB != cvB.end(), sp.m_b.m_varp, "Missing cut for right alias slice LSB");
            UASSERT_OBJ(*itB == sp.m_b.m_lsb, sp.m_b.m_varp,
                        "Unaligned cut for right alias slice LSB");
            size_t segA = varSegBase[idxA] + static_cast<size_t>(itA - cvA.begin());
            size_t segB = varSegBase[idxB] + static_cast<size_t>(itB - cvB.begin());
            int done = 0;
            while (done < sp.m_a.m_width) {
                UASSERT_OBJ(segWidth[segA] == segWidth[segB], sp.m_a.m_varp,
                            "Aligned alias segments have mismatched widths");
                const size_t ra = ufFind(segA);
                const size_t rb = ufFind(segB);
                if (ra != rb) ufParent[rb] = ra;
                done += segWidth[segA];
                ++segA;
                ++segB;
            }
            UASSERT_OBJ(done == sp.m_a.m_width, sp.m_a.m_varp,
                        "Alias slice width mismatch after cuts");
        }
        std::vector<size_t> rootCanon(totalSegs, totalSegs);
        for (size_t i = 0; i < totalSegs; ++i) {
            const size_t r = ufFind(i);
            const size_t b = rootCanon[r];
            if (b == totalSegs) {
                rootCanon[r] = i;
                continue;
            }
            const AstVar* const candp = segVar[i];
            const AstVar* const bestp = segVar[b];
            const bool better = candp->isIO() != bestp->isIO() ? candp->isIO()
                                : declRank.at(candp) != declRank.at(bestp)
                                    ? declRank.at(candp) < declRank.at(bestp)
                                    : segLsb[i] < segLsb[b];
            if (better) rootCanon[r] = i;
        }
        std::vector<PortAlias> modPorts;
        for (size_t v = 0; v < numVars; ++v) {
            AstVar* const varp = vars[v];
            const size_t base = varSegBase[v];
            const size_t nSegs = cutVec[v].size() - 1;
            bool anyRewritten = false;
            std::vector<AliasMapping> mappings;
            for (size_t s = 0; s < nSegs; ++s) {
                const size_t id = base + s;
                const size_t canonId = rootCanon[ufFind(id)];
                AstVar* const canonVarp = segVar[canonId];
                const int localLsb = segLsb[id];
                const int canonLsb = segLsb[canonId];
                const int segW = segWidth[id];
                if (canonVarp != varp || canonLsb != localLsb) anyRewritten = true;
                if (!mappings.empty() && mappings.back().m_canon.m_varp == canonVarp
                    && mappings.back().m_canon.m_lsb + mappings.back().m_canon.m_width
                           == canonLsb) {
                    mappings.back().m_local.m_width += segW;
                    mappings.back().m_canon.m_width += segW;
                } else {
                    mappings.push_back(AliasMapping{SlicePiece{varp, localLsb, segW},
                                                    SlicePiece{canonVarp, canonLsb, segW}});
                }
            }
            if (!anyRewritten) continue;
            if (varp->isPrimaryIO()) {
                varp->v3warn(E_UNSUPPORTED,
                             "Unsupported: Primary IO port in alias: " << varp->prettyNameQ());
                continue;
            }
            if (varp->isIO()) {
                for (const AliasMapping& m : mappings) {
                    UASSERT_OBJ(m.m_canon.m_varp->isIO(), varp,
                                "IO port alias canonical must be IO");
                    if (m.m_canon.m_varp != varp || m.m_canon.m_lsb != m.m_local.m_lsb) {
                        modPorts.push_back(PortAlias{m.m_canon.m_varp, varp, m.m_canon.m_lsb,
                                                     m.m_local.m_lsb, m.m_local.m_width});
                    }
                }
            }
            m_aliasMap.emplace(varp, m_aliasEntries.size());
            m_aliasEntries.emplace_back(varp, std::move(mappings));
            m_allAliasedVars.insert(varp);
        }
        if (!modPorts.empty()) m_modPortAliases(modp) = std::move(modPorts);
    }
    void prepareAliases(AstNodeModule* modp) {
        struct DeferredAlias final {
            AstAlias* m_aliasp;  // Bare internal alias kept unlowered unless linked
            std::vector<const AstVar*> m_vars;  // Variables referenced by m_aliasp
            std::vector<SlicePair> m_pairs;  // Aligned slice pairs for m_aliasp
        };
        std::vector<AstAlias*> aliases;
        std::vector<DeferredAlias> deferred;
        std::vector<SlicePair> allAliasPairs;
        std::vector<SlicePair> slicePairs;
        std::unordered_set<const AstVar*> activeVars;
        std::vector<const AstVar*> worklist;
        std::vector<AstCell*> cells;
        std::unordered_map<const AstVar*, size_t> declRank;
        size_t nextRank = 0;
        const auto markActive = [&](const AstVar* vp) {
            if (activeVars.emplace(vp).second) worklist.push_back(vp);
        };
        for (AstNode* const stmtp : modp->stmtspList()) {
            if (AstAlias* const aliasp = VN_CAST(stmtp, Alias)) {
                bool needsLower = false;
                std::vector<const AstVar*> vars;
                std::vector<SlicePiece> prevPieces;
                std::vector<SlicePair> aliasPairs;
                for (AstNode* const itemp : aliasp->itemspList()) {
                    AstNodeExpr* const exprp = VN_AS(itemp, NodeExpr);
                    if (!VN_IS(exprp, VarRef)) needsLower = true;
                    std::vector<SlicePiece> pieces;
                    AstNodeExpr* badNodep = nullptr;
                    const bool ok
                        = extractSliceRangeRecurse(exprp, 0, exprp->width(), pieces, badNodep);
                    UASSERT_OBJ(ok, badNodep, "Unexpected net alias operand");
                    for (const SlicePiece& piece : pieces) {
                        UASSERT_OBJ(piece.m_varp->isNet(), piece.m_varp, "Non-net alias operand");
                        if (piece.m_varp->direction().isAny()) needsLower = true;
                        vars.push_back(piece.m_varp);
                    }
                    if (!prevPieces.empty()) {
                        appendAlignedSlicePairs(prevPieces, pieces, aliasp, aliasPairs);
                    }
                    prevPieces = std::move(pieces);
                }
                allAliasPairs.insert(allAliasPairs.end(), aliasPairs.begin(), aliasPairs.end());
                if (needsLower) {
                    aliases.push_back(aliasp);
                    slicePairs.insert(slicePairs.end(), aliasPairs.begin(), aliasPairs.end());
                    for (const AstVar* const vp : vars) markActive(vp);
                } else {
                    deferred.push_back(
                        DeferredAlias{aliasp, std::move(vars), std::move(aliasPairs)});
                }
            } else if (AstCell* const cellp = VN_CAST(stmtp, Cell)) {
                if (cellp->modp()->user3p()) cells.push_back(cellp);
            } else if (const AstVar* const varp = VN_CAST(stmtp, Var)) {
                declRank.emplace(varp, nextRank++);
            }
        }
        validateAliasPairs(allAliasPairs);
        if (aliases.empty() && cells.empty()) return;

        std::vector<SlicePair> cellPairs;
        collectCellAliasPairs(cells, declRank, nextRank, cellPairs);
        if (!deferred.empty()) {
            std::unordered_map<const AstVar*, std::vector<size_t>> varToDeferred;
            for (size_t i = 0; i < deferred.size(); ++i) {
                for (const AstVar* const vp : deferred[i].m_vars) {
                    varToDeferred[vp].push_back(i);
                }
            }
            for (const SlicePair& sp : cellPairs) {
                markActive(sp.m_a.m_varp);
                markActive(sp.m_b.m_varp);
            }
            std::vector<bool> lowered(deferred.size(), false);
            for (size_t wi = 0; wi < worklist.size(); ++wi) {
                const auto it = varToDeferred.find(worklist[wi]);
                if (it == varToDeferred.end()) continue;
                for (const size_t idx : it->second) {
                    if (lowered[idx]) continue;
                    lowered[idx] = true;
                    const DeferredAlias& def = deferred[idx];
                    slicePairs.insert(slicePairs.end(), def.m_pairs.begin(), def.m_pairs.end());
                    aliases.push_back(def.m_aliasp);
                    for (const AstVar* const vp : def.m_vars) markActive(vp);
                }
            }  // LCOV_EXCL_LINE -- gcov artifact on loop closing brace
        }
        slicePairs.insert(slicePairs.end(), cellPairs.begin(), cellPairs.end());
        solveAliasCanonicals(modp, slicePairs, declRank);
        for (AstAlias* const aliasp : aliases) {
            VL_DO_DANGLING(pushDeletep(aliasp->unlinkFrBack()), aliasp);
        }
        for (const auto& entry : m_aliasEntries) {
            AstVar* const varp = entry.first;
            if (!varp->isPullup() && !varp->isPulldown()) continue;
            varp->addNextHere(new AstPull{varp->fileline(),
                                          new AstVarRef{varp->fileline(), varp, VAccess::WRITE},
                                          varp->isPullup()});
        }
        if (!m_aliasEntries.empty()) TristateAliasRewriteVisitor{*this, modp};
    }
    void emitAliasShadows(AstNodeModule* modp) {
        for (const auto& entry : m_aliasEntries) {
            AstVar* const varp = entry.first;
            if (varp->isIO()) continue;
            FileLine* const fl = varp->fileline();
            AstVar* triTmpp = nullptr;
            if (m_tgraph.isTristate(varp)) {
                if (VN_IS(modp, Iface)) {
                    varp->v3warn(E_UNSUPPORTED, "Unsupported: Tristate aliased net in interface: "
                                                    << varp->prettyNameQ());
                    continue;
                }
                const auto triIt = m_aliasTriLhs.find(varp);
                UASSERT_OBJ(triIt != m_aliasTriLhs.end(), varp,
                            "Missing tristate assign LHS for aliased net");
                triTmpp = getCreateUnconnVarp(varp, varp->dtypep());
                AstVarRef* const oldp = triIt->second;
                oldp->replaceWith(new AstVarRef{oldp->fileline(), triTmpp, VAccess::WRITE});
                VL_DO_DANGLING(pushDeletep(oldp), oldp);
            }
            for (const AliasMapping& m : entry.second) {
                const bool self = m.m_canon.m_varp == varp && m.m_canon.m_lsb == m.m_local.m_lsb;
                if (!self || triTmpp) {
                    const SlicePiece src
                        = self ? SlicePiece{triTmpp, m.m_local.m_lsb, m.m_local.m_width}
                               : m.m_canon;
                    AstAssignW* const shadowAssp
                        = new AstAssignW{fl, makeSliceExpr(fl, m.m_local, VAccess::WRITE),
                                         makeSliceExpr(fl, src, VAccess::READ)};
                    shadowAssp->user2Or(U2_BOTH);
                    modp->addStmtsp(new AstAlways{shadowAssp});
                }
            }
        }
    }
    AstNodeExpr* getEnp(AstNode* nodep) {
        if (nodep->user1p()) {
            if (AstNodeVarRef* const refp = VN_CAST(nodep, NodeVarRef)) {
                if (refp->varp()->isIO()) {
                    // When reading a tri-state port, we can always use the value
                    // because such port will have resolution logic in upper module.
                    return newAllZerosOrOnes(nodep, true);
                }
            }
        } else {
            // There's no select being built yet, so add what will become a
            // constant output enable driver of all 1's
            nodep->user1p(newAllZerosOrOnes(nodep, true));
        }
        // Otherwise return the previous output enable
        return VN_AS(nodep->user1p(), NodeExpr);
    }
    // Add a ModportVarRef for varp to modportp if not already present
    void addModportVarRefIfMissing(AstModport* modportp, AstVar* varp, VDirection dir) {
        for (AstNode* const mrp : modportp->varspList()) {
            AstModportVarRef* const mvrp = VN_CAST(mrp, ModportVarRef);
            if (mvrp && mvrp->varp() == varp) return;  // Already present
        }
        AstModportVarRef* const mvrp = new AstModportVarRef{varp->fileline(), varp->name(), dir};
        mvrp->varp(varp);
        modportp->addVarsp(mvrp);
    }
    // The module declaring the variable, or nullptr for one this pass made
    AstNodeModule* varOwnerp(const AstVar* varp) const {
        const auto it = m_varOwnerps.find(varp);
        return it == m_varOwnerps.end() ? nullptr : it->second;
    }
    AstVar* getCreateEnVarp(AstVar* invarp, bool isTop) {
        // Return the master __en for the specified input variable
        if (!invarp->user1p()) {
            AstVar* const newp
                = new AstVar{invarp->fileline(), isTop ? VVarType::VAR : VVarType::MODULETEMP,
                             invarp->name() + "__en", invarp};
            // Inherited VDirection::INPUT
            UINFO(9, "       newenv " << newp);
            // If the variable belongs to a different module (e.g. interface),
            // create __en in that module so VarXRefs with the same dotted path can reach it.
            AstNodeModule* const ownerModp = varOwnerp(invarp);
            if (ownerModp && ownerModp != m_modp) {
                ownerModp->addStmtsp(newp);
                // Add __en to any modports that reference the original var,
                // so VarXRefs through modport paths can resolve it.
                for (AstNode* const stmtp : ownerModp->stmtspList()) {
                    AstModport* const modportp = VN_CAST(stmtp, Modport);
                    if (!modportp) continue;
                    for (AstNode* const mrp : modportp->varspList()) {
                        AstModportVarRef* const mvrp = VN_CAST(mrp, ModportVarRef);
                        if (mvrp && mvrp->varp() == invarp) {
                            addModportVarRefIfMissing(modportp, newp, VDirection::INPUT);
                            break;
                        }
                    }
                }
            } else {
                modAddStmtp(invarp, newp);
            }
            invarp->user1p(newp);  // find envar given invarp
        }
        return VN_AS(invarp->user1p(), Var);
    }
    AstVarRef* newEnVarRefp(const AstVarRef* origp) {
        // Read of the __en variable of origp, which lives beside the original, e.g. in a package
        AstVarRef* const refp = new AstVarRef{
            origp->fileline(), getCreateEnVarp(origp->varp(), false), VAccess::READ};
        refp->classOrPackagep(origp->classOrPackagep());
        return refp;
    }
    AstConst* getNonZConstp(AstConst* const constp) {
        FileLine* const fl = constp->fileline();
        V3Number numz{constp, constp->width()};
        numz.opBitsZ(constp->num());  // Z->1, else 0
        V3Number numz0{constp, constp->width()};
        numz0.opNot(numz);  // Z->0, else 1
        return new AstConst{fl, numz0};
    }
    AstAssign* newTristateSample(AstNodeExpr* const exprp) {
        FileLine* const fl = exprp->fileline();
        AstVar* const varp = newTristateTemp(fl, exprp->dtypep());
        exprp->replaceWith(new AstVarRef{fl, varp, VAccess::READ});
        return newTristateAssign(new AstVarRef{fl, varp, VAccess::WRITE}, exprp);
    }
    AstArraySel* newArrayEnable(AstArraySel* const selp, AstNodeExpr* const fromp) {
        if (!selp->bitp()->isPure()) {
            m_rhsSamplesp = AstNode::addNext(m_rhsSamplesp, newTristateSample(selp->bitp()));
        }
        return new AstArraySel{selp->fileline(), fromp, selp->bitp()->cloneTreePure(false)};
    }
    AstNodeExpr* getEnExprBasedOnOriginalp(AstNodeExpr* const nodep) {
        if (AstVarRef* const varrefp = VN_CAST(nodep, VarRef)) {
            return newEnVarRefp(varrefp);
        } else if (AstVarXRef* const xrefp = VN_CAST(nodep, VarXRef)) {
            AstVar* const enVarp = getCreateEnVarp(xrefp->varp(), false);
            return newVarXRef(xrefp->fileline(), enVarp, xrefp->dotted(), VAccess::READ,
                              xrefp->inlinedDots());
        } else if (AstConst* const constp = VN_CAST(nodep, Const)) {
            return getNonZConstp(constp);
        } else if (AstExtend* const extendp = VN_CAST(nodep, Extend)) {
            // Extend inserts 0 at the beginning. 0 in __en variable means that this bit equals z,
            // so in order to preserve the value of the original AstExtend node we should insert 1
            // instead of 0. To extend __en expression we have to negate its lhsp() and then negate
            // whole extend.

            // Unlink lhsp before copying to save unnecessary copy of lhsp
            AstNodeExpr* const lhsp = extendp->lhsp()->unlinkFrBack();
            AstExtend* const enExtendp = extendp->cloneTree(false);
            extendp->lhsp(lhsp);
            AstNodeExpr* const enLhsp = getEnExprBasedOnOriginalp(lhsp);
            enExtendp->lhsp(new AstNot{enLhsp->fileline(), enLhsp});
            return new AstNot{enExtendp->fileline(), enExtendp};
        } else if (AstArraySel* const selp = VN_CAST(nodep, ArraySel)) {
            return newArrayEnable(selp, getEnExprBasedOnOriginalp(selp->fromp()));
        } else if (AstSliceSel* const selp = VN_CAST(nodep, SliceSel)) {
            return newSliceSelect(selp, getEnExprBasedOnOriginalp(selp->fromp()));
        } else if (AstSel* const selp = VN_CAST(nodep, Sel)) {
            AstNodeExpr* const fromp = selp->fromp()->unlinkFrBack();
            AstSel* const enSelp = selp->cloneTree(false);
            selp->fromp(fromp);
            AstNodeExpr* const enFromp = getEnExprBasedOnOriginalp(fromp);
            enSelp->fromp(enFromp);
            return enSelp;
        } else {
            nodep->v3warn(E_UNSUPPORTED,
                          "Unsupported tristate construct: " << nodep->prettyTypeNameQ()
                                                             << " in function " << __func__);
            return nullptr;
        }
    }
    AstVar* getCreateOutVarp(AstVar* invarp, bool isTop) {
        // Return the master __out for the specified input variable
        if (!m_varAux(invarp).outVarp) {
            AstVar* const newp
                = new AstVar{invarp->fileline(), isTop ? VVarType::VAR : VVarType::MODULETEMP,
                             invarp->name() + "__out", invarp};
            // Inherited VDirection::OUTPUT
            UINFO(9, "       newout " << newp);
            modAddStmtp(invarp, newp);
            m_varAux(invarp).outVarp = newp;  // find outvar given invarp
        }
        return m_varAux(invarp).outVarp;
    }
    AstVar* getCreateUnconnVarp(AstNode* fromp, AstNodeDType* dtypep,
                                VVarType varType = VVarType::MODULETEMP) {
        AstVar* const newp = new AstVar{fromp->fileline(), varType,
                                        "__Vtriunconn" + cvtToStr(m_unique++), dtypep};
        UINFO(9, "       newunc " << newp);
        modAddStmtp(newp, newp);
        return newp;
    }

    LhsProjection newLhsProjection(AstNodeExpr* lhsp, AstNodeVarRef* targetp, AstNodeExpr* enp) {
        // LHS concatenations are split before V3Tristate. Clone the remaining LHS expression so
        // the data and enable assignments update the same footprint.
        AstNodeExpr* const newLhsp = lhsp->cloneTreePure(false);
        // user1p carries pass-local enable ownership, not semantic AST state. Sharing those
        // pointers with the projected LHS would leave the clone referring to enable nodes owned
        // by the original assignment.
        newLhsp->foreach([](AstNode* nodep) { nodep->user1p(nullptr); });
        AstNodeVarRef* const newVarrefp = targetp->clonep();
        UASSERT_OBJ(newVarrefp, targetp, "Procedural tristate LHS clone lost variable reference");
        return LhsProjection{newLhsp, newVarrefp, enp};
    }

    void mapInsertLhsVarRef(AstNodeVarRef* nodep) {
        UINFO(9, "    mapInsertLhsVarRef " << nodep);
        AstVar* const keyp = nodep->varp();
        const auto pair = m_lhsmap.emplace(keyp, nullptr);
        if (pair.second) pair.first->second = new RefStrengthVec;
        AstNodeExpr* enLhsp = nullptr;
        AstNodeVarRef* enVarrefp = nullptr;
        AstNodeExpr* enRhsp = nullptr;
        const auto enIt = m_assignEnps.find(m_assignp);
        // Struct and union resolver expressions require member-wise lowering. Keep their
        // established per-assignment path until procedural coalescing provides that
        // representation.
        const bool canCombineProcedural = !VN_IS(keyp->dtypep()->skipRefp(), NodeUOrStructDType);
        const AstNodeProcedure* const procedurep
            = enIt != m_assignEnps.end() && canCombineProcedural ? m_procedurep : nullptr;
        if (procedurep) {
            LhsProjection projection
                = newLhsProjection(m_assignp->lhsp(), nodep, enIt->second->cloneTreePure(false));
            enLhsp = projection.m_lhsp;
            enVarrefp = projection.m_varrefp;
            enRhsp = projection.m_enp;
        }
        pair.first->second->push_back(RefStrength{nodep, m_assignp, procedurep, enLhsp, enVarrefp,
                                                  enRhsp, m_currentStrength, m_currentDelayp});
        if (m_arraySelectionp) pair.first->second->back().m_selection = *m_arraySelectionp;
    }

    AstNodeExpr* newEnableDeposit(AstSel* selp, AstNodeExpr* enp) {
        // Form a "deposit" instruction for given enable, using existing select as a template.
        // Would be nicer if we made this a new AST type
        AstNodeExpr* const newp = new AstShiftL{
            selp->fileline(), new AstExtend{selp->fileline(), enp, selp->fromp()->width()},
            selp->lsbp()->cloneTreePure(false), selp->fromp()->width()};
        return newp;
    }

    void setPullDirection(AstVar* varp, AstPull* pullp) {
        const AstPull* const oldpullp = m_varAux(varp).pullp;
        if (!oldpullp) {
            m_varAux(varp).pullp = pullp;  // save off to indicate the pull direction
        } else {
            if (oldpullp->direction() != pullp->direction()) {
                pullp->v3warn(E_UNSUPPORTED, "Unsupported: Conflicting pull directions.\n"
                                                 << pullp->warnContextPrimary() << '\n'
                                                 << oldpullp->warnOther()
                                                 << "... Location of conflicting pull.\n"
                                                 << oldpullp->warnContextSecondary());
            }
        }
    }

    void setBitPullDirection(AstVar* varp, int bitIndex, int direction) {
        // Set pull direction for a specific bit of a bus.
        // direction: 1 = pullup, 0 = pulldown
        auto& bitPulls = m_varAux(varp).bitPulls;
        auto it = bitPulls.find(bitIndex);
        if (it != bitPulls.end() && it->second != direction) {
            varp->v3warn(E_UNSUPPORTED, "Conflicting pullup/pulldown direction on bit "
                                            << bitIndex << " of " << varp->prettyNameQ());
        }
        bitPulls[bitIndex] = direction;
    }

    void propagatePulls(AstNodeExpr* const targetp, const AuxAstVar& source,
                        const int sourceOffset = 0) {
        if (!source.pullp && source.bitPulls.empty()) return;
        if (const AstNodeStream* const streamp = VN_CAST(targetp, NodeStream)) {
            if (VN_IS(streamp, StreamR)) {
                propagatePulls(streamp->lhsp(), source, sourceOffset);
            } else {
                const int width = streamp->width();
                const int slice
                    = std::min<uint32_t>(VN_AS(streamp->rhsp(), Const)->toUInt(), width);
                AuxAstVar reordered;
                reordered.pullp = source.pullp;
                for (auto it = source.bitPulls.lower_bound(sourceOffset);
                     it != source.bitPulls.end() && it->first < sourceOffset + width; ++it) {
                    const int bit = it->first - sourceOffset;
                    const int start = (bit / slice) * slice;
                    const int bits = std::min(slice, width - start);
                    reordered.bitPulls.emplace(width - start - bits + (bit - start), it->second);
                }
                propagatePulls(streamp->lhsp(), reordered);
            }
            return;
        }
        if (const AstConcat* const concatp = VN_CAST(targetp, Concat)) {
            // The right operand maps to the lower bits of the original port.
            propagatePulls(concatp->rhsp(), source, sourceOffset);
            propagatePulls(concatp->lhsp(), source, sourceOffset + concatp->rhsp()->width());
            return;
        }
        AstNodeExpr* basep = targetp;
        int offset = 0;
        while (const AstSel* const selp = VN_CAST(basep, Sel)) {
            // V3Width normalizes packed indices to zero-based bit offsets and requires
            // constant selection indices on output/inout connections.
            const AstConst* const indexp = VN_AS(selp->lsbp(), Const);
            offset += indexp->toSInt();
            basep = selp->fromp();
        }
        if (VN_IS(basep, ArraySel) || VN_IS(basep, Replicate) || VN_IS(basep, SliceSel)
            || VN_IS(basep, StructSel) || VN_IS(basep, VarXRef)) {
            basep->v3warn(E_UNSUPPORTED, "Unsupported: Pull propagation through port connection: "
                                             << basep->prettyTypeNameQ() << ".");
            basep->user2Or(U2_PULL_UNSUPPORTED);
            return;
        }
        AstVarRef* const refp = VN_AS(basep, VarRef);
        const int bits = targetp->width();
        if (AstPull* const pullp = source.pullp) {
            if (basep == targetp) {
                setPullDirection(refp->varp(), pullp);
            } else {
                for (int i = 0; i < bits; ++i) {
                    setBitPullDirection(refp->varp(), offset + i, pullp->direction());
                }
            }
        }
        for (auto it = source.bitPulls.lower_bound(sourceOffset);
             it != source.bitPulls.end() && it->first < sourceOffset + bits; ++it) {
            setBitPullDirection(refp->varp(), offset + it->first - sourceOffset, it->second);
        }
    }

    AstConst* newPullValue(AstVar* const varp, const int width) {
        const AuxAstVar& aux = m_varAux(varp);
        const bool pullup = aux.pullp && aux.pullp->direction() == 1;

        // Bits without explicit pull retain the whole-variable pull direction.
        // V3Number::setBit silently no-ops if bitIndex exceeds the variable width.
        V3Number num{varp, width, 0};
        if (pullup) num.setAllBits1();
        for (const auto& pair : aux.bitPulls) {
            num.setBit(pair.first, pair.second);
        }  // LCOV_EXCL_LINE
        return new AstConst{varp->fileline(), num};
    }

    void checkUnhandled(AstNode* nodep) {
        // Check for unsupported tristate constructs. This is not a 100% check.
        // The best way would be to visit the tree again and find any user1p()
        // pointers that did not get picked up and expanded.
        // Keep the specific pull diagnostic instead of diagnosing the same LHS again.
        if (m_alhs && nodep->user1p() && !(nodep->user2() & U2_PULL_UNSUPPORTED)) {
            nodep->v3warn(E_UNSUPPORTED,
                          "Unsupported LHS tristate construct: " << nodep->prettyTypeNameQ());
        }
        // Ignore Var because they end up adjacent to statements
        if ((nodep->op1p() && nodep->op1p()->user1p() && !VN_IS(nodep->op1p(), Var))
            || (nodep->op2p() && nodep->op2p()->user1p() && !VN_IS(nodep->op2p(), Var))
            || (nodep->op3p() && nodep->op3p()->user1p() && !VN_IS(nodep->op3p(), Var))
            || (nodep->op4p() && nodep->op4p()->user1p() && !VN_IS(nodep->op4p(), Var))) {
            nodep->v3warn(E_UNSUPPORTED,
                          "Unsupported tristate construct: " << nodep->prettyTypeNameQ());
        }
    }

    void insertTristates(AstNodeModule* nodep) {
        // Go through all the vars and find any that are outputs without drivers
        // or inouts without high-Z logic and put a 1'bz driver on them and add
        // them to the lhs map so they get expanded correctly.
        const TristateGraph::VarVec vars = m_tgraph.tristateVars();
        for (auto varp : vars) {
            if (!m_tgraph.isTristate(varp)) continue;
            const auto it = m_lhsmap.find(varp);
            if (it != m_lhsmap.end()) continue;
            // This variable is floating, set output enable to always be off on this assign.
            // For pullup/pulldown vars, use pull value with en=0 - the final resolution will
            // apply the pull formula: final = (driven_value & en) | (~en & pull_value)
            UINFO(8, "  Adding driver to var " << varp);
            const AstPull* const pullp = m_varAux(varp).pullp;
            const bool pullValue = pullp && pullp->direction() == 1;
            AstNodeExpr* const valuep = newAllZerosOrOnes(varp, pullValue);
            AstVarRef* const varrefp = new AstVarRef{varp->fileline(), varp, VAccess::WRITE};
            AstAssignW* const newp = new AstAssignW{varp->fileline(), varrefp, valuep};
            UINFO(9, "       newoev " << newp);
            varrefp->user1p(newAllZerosOrOnes(varp, false));  // en=0 for floating/pullup vars
            nodep->addStmtsp(new AstAlways{newp});
            mapInsertLhsVarRef(varrefp);  // insertTristates will convert
            //                               // to a varref to the __out# variable
        }

        // Now go through the lhs driver map and generate the output
        // enable logic for any tristates.
        // Note there might not be any drivers.
        for (AstVar* varp : vars) {  // Use vector instead of m_lhsmap iteration for stability
            const std::map<AstVar*, RefStrengthVec*>::iterator it = m_lhsmap.find(varp);
            if (it == m_lhsmap.end()) continue;
            AstVar* const invarp = it->first;
            RefStrengthVec* refsp = it->second;
            // Figure out if this var needs tristate expanded.
            if (m_tgraph.isTristate(invarp)) {
                // Check if the var is owned by a different module (cross-module reference).
                // For interface vars this is expected; for regular modules it's unsupported.
                AstNodeModule* const ownerModp = varOwnerp(invarp);
                const bool isCrossModule = ownerModp && ownerModp != nodep;
                const bool isIfaceTri = isCrossModule && VN_IS(ownerModp, Iface);

                if (isCrossModule && !isIfaceTri) {
                    // Hierarchical writes to non-interface module tri wires are unsupported
                    for (const RefStrength& rs : *refsp) {
                        if (VN_IS(rs.m_varrefp, VarXRef)) {
                            rs.m_varrefp->v3warn(
                                E_UNSUPPORTED,
                                "Unsupported tristate construct: hierarchical driver"
                                " of non-interface tri signal: "
                                    << invarp->prettyNameQ());
                            break;
                        }
                    }
                } else if (isIfaceTri) {
                    // Mark here too, so a net made tristate only by an external 'z driver
                    // still captures a plain cross-hierarchy driver processed later.
                    m_varAux(invarp).ifaceTristate = true;
                    // Interface tristate vars: drivers from different interface instances
                    // must be processed separately. E.g. io_ifc.d and io_ifc_local.d both
                    // target the same AstVar d in the ifc interface, but each instance needs
                    // its own contribution slot. Drivers of one instance share a slot, so
                    // writes from named scopes of one process resolve as one driver.
                    std::map<string, RefStrengthVec> partitions;
                    for (const RefStrength& rs : *refsp) {
                        // Before V3Inline, a driver in another module is a hierarchical reference
                        const AstVarXRef* const xrefp = VN_CAST(rs.m_varrefp, VarXRef);
                        UASSERT_OBJ(
                            xrefp, rs.m_varrefp,
                            "Cross-module interface driver must be a hierarchical reference");
                        UASSERT_OBJ(!xrefp->resolvedDotted().empty(), xrefp,
                                    "Interface driver without a resolved scope path");
                        partitions[xrefp->resolvedDotted()].push_back(rs);
                    }
                    for (auto& kv : partitions) {
                        insertTristatesSignal(nodep, invarp, &kv.second, true, kv.first,
                                              findModportForDotted(nodep, kv.first));
                    }
                } else if (VN_IS(nodep, Iface) && !invarp->isIO()) {
                    // Local driver in an interface module - use contribution mechanism
                    // so it can be combined with any external drivers later. Record that
                    // this interface net is tristate, so a module that drives it across
                    // hierarchy with a plain (non-Z) assign is also routed through the
                    // contribution mechanism (its own graph has no Z to mark it tristate).
                    m_varAux(invarp).ifaceTristate = true;
                    insertTristatesSignal(nodep, invarp, refsp, true, "", nullptr);
                } else {
                    insertTristatesSignal(nodep, invarp, refsp, false, "", nullptr);
                }
            } else {
                UINFO(8, "  NO TRISTATE ON:" << invarp);
            }
            // Delete the map and vector list now that we have expanded it.
            m_lhsmap.erase(invarp);
            VL_DO_DANGLING(delete refsp, refsp);
        }
    }

    static AstNodeExpr* selectFromp(AstNodeExpr* const nodep) {
        if (const AstSel* const selp = VN_CAST(nodep, Sel)) return selp->fromp();
        if (const AstArraySel* const selp = VN_CAST(nodep, ArraySel)) return selp->fromp();
        if (const AstSliceSel* const selp = VN_CAST(nodep, SliceSel)) return selp->fromp();
        return nullptr;
    }

    static ArraySelection fixedArraySelection(AstNodeExpr* lhsp) {
        while (const AstSel* const selp = VN_CAST(lhsp, Sel)) lhsp = selp->fromp();
        if (!VN_IS(lhsp, ArraySel) && !VN_IS(lhsp, SliceSel)) return {};

        ArraySelection selection;
        selection.m_selectp = lhsp;
        if (const AstSliceSel* const slicep = VN_CAST(lhsp, SliceSel)) {
            lhsp = slicep->fromp();
            const AstUnpackArrayDType* const dtypep
                = VN_AS(lhsp->dtypep()->skipRefp(), UnpackArrayDType);
            const VNumRange& range = slicep->declRange();
            if (range.lo() < 0 || range.hi() >= dtypep->elementsConst()) return {};
            selection.m_offset = range.lo();
        }
        while (const AstArraySel* const selp = VN_CAST(lhsp, ArraySel)) {
            const AstConst* const indexp = VN_CAST(selp->bitp(), Const);
            if (!indexp || indexp->num().isFourState() || indexp->width() > 64) return {};
            lhsp = selp->fromp();
            const AstUnpackArrayDType* const dtypep
                = VN_AS(lhsp->dtypep()->skipRefp(), UnpackArrayDType);
            const uint64_t index = indexp->toUQuad();
            if (index >= static_cast<uint64_t>(dtypep->elementsConst())) return {};
            selection.m_indices.push_back(static_cast<uint32_t>(index));
        }
        if (!VN_IS(lhsp, NodeVarRef)) return {};
        std::reverse(selection.m_indices.begin(), selection.m_indices.end());
        return selection;
    }

    static AstNodeStmt* newFixedArrayContribution(const ArrayResolution& resolution,
                                                  const ArraySelection& selection,
                                                  const TristateSignals& driver,
                                                  const TristateSignals& strength) {
        ArrayResolution selected;
        size_t dim = selection.m_indices.size();
        const AstNodeDType* dtypep = selection.m_selectp->dtypep();
        while (const AstUnpackArrayDType* const arrayp
               = VN_CAST(dtypep->skipRefp(), UnpackArrayDType)) {
            selected.m_dimensions.push_back(
                ArrayDimension{resolution.m_dimensions[dim++].m_indexp,
                               static_cast<uint32_t>(arrayp->elementsConst())});
            dtypep = arrayp->subDTypep();
        }

        FileLine* const fl = selection.m_selectp->fileline();
        AstNodeExpr* const valuep
            = newTristateElementRef(fl, driver.m_valuep, VAccess::READ, selected);
        AstNodeExpr* const enablep
            = newTristateElementRef(fl, driver.m_enablep, VAccess::READ, selected);
        AstNodeExpr* const valueLhsp
            = newTristateElementRef(fl, strength.m_valuep, VAccess::WRITE, selected, &selection);
        AstNodeExpr* const enableLhsp
            = newTristateElementRef(fl, strength.m_enablep, VAccess::WRITE, selected, &selection);
        AstNodeExpr* const oldValuep
            = newTristateElementRef(fl, strength.m_valuep, VAccess::READ, selected, &selection);
        AstNodeExpr* const oldEnablep
            = newTristateElementRef(fl, strength.m_enablep, VAccess::READ, selected, &selection);
        selected.m_stmtsp = newTristateAssign(
            valueLhsp, new AstOr{fl, oldValuep, new AstAnd{fl, valuep, enablep}});
        selected.m_stmtsp->addNext(newTristateAssign(
            enableLhsp, new AstOr{fl, oldEnablep, enablep->cloneTreePure(false)}));
        return newTristateArrayLoops(fl, selected);
    }

    void aggregateTriSameStrength(AstNodeModule* nodep, AstVar* const varp, AstVar* const envarp,
                                  RefStrengthVec::iterator beginStrength,
                                  RefStrengthVec::iterator endStrength,
                                  ArrayResolution& resolution) {
        // Separate procedural processes are independent drivers, but ordered assignments within
        // one process form a single driver. Create data and enable variables for each driver, then
        // aggregate independent drivers using | to form assignments to varp and envarp.
        struct DriverGroup final {
            const AstNodeProcedure* m_procedurep;  // Process owning these assignments
            std::vector<RefStrength*> m_refsp;  // Ordered assignments in this driver
        };
        std::vector<DriverGroup> drivers;
        std::map<const AstNodeProcedure*, size_t> procedureToDriver;
        for (auto it = beginStrength; it != endStrength; ++it) {
            if (it->m_procedurep) {
                const auto emplaced = procedureToDriver.emplace(it->m_procedurep, drivers.size());
                if (!emplaced.second) {
                    drivers[emplaced.first->second].m_refsp.push_back(&*it);
                    continue;
                }
            }  // LCOV_EXCL_LINE -- GCC exception cleanup branch
            drivers.push_back(DriverGroup{it->m_procedurep, {&*it}});
        }

        AstNodeDType* const signalDTypep = beginStrength->m_varrefp->varp()->dtypep();
        AstNodeStmt* fixedsp = nullptr;
        AstNodeExpr* orp = nullptr;
        AstNodeExpr* enp = nullptr;

        for (DriverGroup& driver : drivers) {
            // Create the new LHS data and enable variables for this driver.
            const ArraySelection& selection = driver.m_refsp.front()->m_selection;
            AstNodeExpr* const selectp = selection.m_selectp;
            AstNodeDType* const driverDTypep = selectp ? selectp->dtypep() : signalDTypep;
            AstVar* const newLhsp = new AstVar{varp->fileline(), VVarType::MODULETEMP,
                                               varp->name() + "__out" + cvtToStr(m_unique),
                                               driverDTypep};  // 2-state ok; sep enable
            newLhsp->setDfgTriLowered();
            UINFO(9, "       newout " << newLhsp);
            nodep->addStmtsp(newLhsp);
            AstVar* const newEnLhsp = new AstVar{
                varp->fileline(), VVarType::MODULETEMP,
                varp->name() + "__en" + std::to_string(m_unique++), driverDTypep};  // 2-state ok
            newEnLhsp->setDfgTriLowered();
            UINFO(9, "       newenlhsp " << newEnLhsp);
            nodep->addStmtsp(newEnLhsp);

            if (selectp) {
                fixedsp = AstNode::addNext(
                    fixedsp, newFixedArrayContribution(resolution, selection, {newLhsp, newEnLhsp},
                                                       {varp, envarp}));
            }
            for (RefStrength* const refStrengthp : driver.m_refsp) {
                AstNodeVarRef* refp = refStrengthp->m_varrefp;

                // The fixed selection becomes the whole compact driver. Replace a VarXRef
                // as well, since its dotted path does not apply to the local driver.
                if (selectp || VN_IS(refp, VarXRef)) {
                    AstVarRef* const localRefp
                        = new AstVarRef{refp->fileline(), newLhsp, VAccess::WRITE};
                    // Preserve ownership of any detached enable tree for the existing end-of-pass
                    // cleanup, regardless of whether this is a procedural driver.
                    localRefp->user1p(refp->user1p());
                    refp->user1p(nullptr);
                    AstNodeExpr* replacedp = selectp ? selectp : refp;
                    replacedp->replaceWith(localRefp);
                    VL_DO_DANGLING(pushDeletep(replacedp), replacedp);
                    refp = localRefp;
                    refStrengthp->m_varrefp = localRefp;
                } else {
                    refp->varp(newLhsp);
                }

                if (driver.m_procedurep) {
                    UASSERT_OBJ(refStrengthp->m_assignp, refp,
                                "Procedural tristate driver without assignment");
                    UASSERT_OBJ(refStrengthp->m_enLhsp && refStrengthp->m_enVarrefp
                                    && refStrengthp->m_enRhsp,
                                refp, "Procedural tristate driver without projected enable");

                    AstNodeExpr* enLhsp = refStrengthp->m_enLhsp;
                    AstNodeVarRef* const enVarrefp = refStrengthp->m_enVarrefp;
                    if (VN_IS(enVarrefp, VarXRef)) {
                        AstVarRef* const localRefp
                            = new AstVarRef{enVarrefp->fileline(), newEnLhsp, VAccess::WRITE};
                        if (enLhsp == enVarrefp) {
                            enLhsp = localRefp;
                            VL_DO_DANGLING(enVarrefp->deleteTree(), enVarrefp);
                        } else {
                            enVarrefp->replaceWith(localRefp);
                            VL_DO_DANGLING(pushDeletep(enVarrefp), enVarrefp);
                        }
                    } else {
                        enVarrefp->varp(newEnLhsp);
                    }
                    UINFO(9, "       new procedural enable LHS " << enLhsp);
                    m_proceduralEnables[refStrengthp->m_assignp].push_back(
                        ProceduralEnable{enLhsp, refStrengthp->m_enRhsp});
                    refStrengthp->m_enLhsp = nullptr;
                    refStrengthp->m_enVarrefp = nullptr;
                    refStrengthp->m_enRhsp = nullptr;
                } else {
                    AstAssignW* const enLhspAssignp = new AstAssignW{
                        refp->fileline(),
                        new AstVarRef{refp->fileline(), newEnLhsp, VAccess::WRITE}, getEnp(refp)};
                    if (refStrengthp->m_delayp) {
                        enLhspAssignp->timingControlp(refStrengthp->m_delayp->cloneTree(false));
                    }
                    UINFO(9, "       newenlhspAssignp " << enLhspAssignp);
                    nodep->addStmtsp(new AstAlways{enLhspAssignp});
                }
            }

            if (selectp) continue;

            // Append this driver to the resolution logic.
            FileLine* const fl = driver.m_refsp.front()->m_varrefp->fileline();
            AstNodeExpr* const valuep
                = newTristateElementRef(fl, newLhsp, VAccess::READ, resolution);
            AstNodeExpr* const enablep
                = newTristateElementRef(fl, newEnLhsp, VAccess::READ, resolution);
            AstNodeExpr* const andp = new AstAnd{fl, valuep, enablep};

            // or this to the others
            orp = orp ? new AstOr{fl, orp, andp} : andp;
            AstNodeExpr* const enRefp = enablep->cloneTreePure(false);
            enp = enp ? new AstOr{fl, enp, enRefp} : enRefp;
        }

        FileLine* const fl = varp->fileline();
        if (fixedsp) {
            // Initialize the strength arrays from the dense drivers, then accumulate each
            // fixed driver only over the range it can write.
            AstNodeStmt* initsp;
            if (orp) {
                ArrayResolution dense;
                dense.m_dimensions = resolution.m_dimensions;
                addTristateResolutionAssign(newTristateElementRef(fl, varp, VAccess::WRITE, dense),
                                            orp, dense);
                addTristateResolutionAssign(
                    newTristateElementRef(fl, envarp, VAccess::WRITE, dense), enp, dense);
                initsp = newTristateArrayLoops(fl, dense);
            } else {
                initsp = newTristateAssign(new AstVarRef{fl, varp, VAccess::WRITE},
                                           newAllZerosOrOnes(varp, false));
                initsp->addNext(newTristateAssign(new AstVarRef{fl, envarp, VAccess::WRITE},
                                                  newAllZerosOrOnes(envarp, false)));
            }
            resolution.m_strengthsp
                = AstNode::addNext(resolution.m_strengthsp, AstNode::addNext(initsp, fixedsp));
            return;
        }

        addTristateResolutionAssign(new AstVarRef{fl, varp, VAccess::WRITE}, orp, resolution);
        addTristateResolutionAssign(new AstVarRef{fl, envarp, VAccess::WRITE}, enp, resolution);
    }

    void insertUnpackedProceduralEnables(AstNodeAssign* const assignp,
                                         const std::vector<ProceduralEnable>& enables) {
        FileLine* const fl = assignp->fileline();
        if (assignp->timingControlp()) {
            assignp->v3warn(
                E_UNSUPPORTED,
                "Unsupported: Intra-assignment timing control on a tristate unpacked array.");
        }
        const int count = static_cast<int>(enables.size());
        AstUnpackArrayDType* const sampleDTypep
            = new AstUnpackArrayDType{fl, assignp->lhsp()->dtypep(), new AstRange{fl, 0, count}};
        v3Global.rootp()->typeTablep()->addTypesp(sampleDTypep);
        AstConsArray* const valuesp = new AstConsArray{fl, sampleDTypep};
        valuesp->valuep(0, assignp->rhsp()->unlinkFrBack());
        for (int i = 0; i < count; ++i) valuesp->valuep(i + 1, enables[i].m_rhsp);

        // Sample the right-hand sides before either result changes. Unpacked arrays cannot be
        // operands of the packed concatenation used for integral assignments.
        AstVar* const samplep = newTristateTemp(fl, sampleDTypep);
        assignp->addHereThisAsNext(
            new AstAssign{fl, new AstVarRef{fl, samplep, VAccess::WRITE}, valuesp});
        for (int i = 0; i < count; ++i) {
            AstNodeAssign* const enableAssignp = assignp->cloneType(
                enables[i].m_lhsp,
                new AstArraySel{fl, new AstVarRef{fl, samplep, VAccess::READ}, i + 1});
            enableAssignp->dtypeFrom(enableAssignp->lhsp());
            assignp->addHereThisAsNext(enableAssignp);
        }
        assignp->rhsp(new AstArraySel{fl, new AstVarRef{fl, samplep, VAccess::READ}, 0});
        assignp->dtypeFrom(assignp->lhsp());
    }

    void insertProceduralEnableAssignments(AstNodeModule* nodep) {
        for (auto& assignEnables : m_proceduralEnables) {
            AstNodeAssign* const assignp = assignEnables.first;
            if (VN_IS(assignp->lhsp()->dtypep()->skipRefp(), UnpackArrayDType)) {
                insertUnpackedProceduralEnables(assignp, assignEnables.second);
                continue;
            }
            AstNodeExpr* combinedLhsp = assignp->lhsp()->unlinkFrBack();
            AstNodeExpr* combinedRhsp = assignp->rhsp()->unlinkFrBack();
            for (ProceduralEnable& enable : assignEnables.second) {
                combinedLhsp = new AstConcat{assignp->fileline(), enable.m_lhsp, combinedLhsp};
                combinedRhsp = new AstConcat{assignp->fileline(), enable.m_rhsp, combinedRhsp};
            }

            if (!VN_IS(assignp, AssignDly) && assignp->timingControlp()) {
                // A blocking intra-assignment timing control must suspend only once. Sample data
                // and enables together, then apply both after the timing control completes.
                AstVar* const sampledp
                    = new AstVar{assignp->fileline(), VVarType::MODULETEMP,
                                 "__VtriSample" + cvtToStr(m_unique++), combinedRhsp->dtypep()};
                nodep->addStmtsp(sampledp);
                assignp->lhsp(new AstVarRef{assignp->fileline(), sampledp, VAccess::WRITE});
                assignp->rhsp(combinedRhsp);
                assignp->dtypeFrom(combinedRhsp);
                AstAssign* const applyp
                    = new AstAssign{assignp->fileline(), combinedLhsp,
                                    new AstVarRef{assignp->fileline(), sampledp, VAccess::READ}};
                UINFO(9, "       new timed procedural tristate apply " << applyp);
                assignp->addNextHere(applyp);
            } else {
                // Keeping data and enables in one assignment preserves NBA scheduling and makes
                // every partial LHS update affect the identical enable footprint.
                assignp->lhsp(combinedLhsp);
                assignp->rhsp(combinedRhsp);
                assignp->dtypeFrom(combinedRhsp);
                UINFO(9, "       augmented procedural tristate assignment " << assignp);
            }
        }
        m_proceduralEnables.clear();
    }

    // isIfaceTri: true when the var is a tristate in an interface module (local or external).
    // ifaceDottedPath/ifaceModportp are non-empty only for external (cross-module) drivers;
    // empty for local drivers within the interface itself. ifaceDottedPath is the interface
    // instance path relative to nodep, recorded by V3LinkDot.
    void insertTristatesSignal(AstNodeModule* nodep, AstVar* const invarp, RefStrengthVec* refsp,
                               bool isIfaceTri, const string& ifaceDottedPath,
                               AstModport* ifaceModportp) {
        UINFO(8, "  TRISTATE EXPANDING:" << invarp);
        ++m_statTriSigs;
        m_tgraph.didProcess(invarp);
        if (const AstUnpackArrayDType* const arrayp
            = VN_CAST(invarp->dtypep()->skipRefp(), UnpackArrayDType)) {
            if (isIfaceTri) {
                refsp->front().m_varrefp->v3warn(
                    E_UNSUPPORTED,
                    "Unsupported: Tristate resolution of unpacked array in interface: "
                        << invarp->prettyNameQ() << ".");
                return;
            }
            const AstStructDType* const structp = VN_CAST(arrayp->elemDTypep(), StructDType);
            if (structp && !structp->packed()) {
                invarp->v3warn(
                    E_UNSUPPORTED,
                    "Unsupported: Tristate resolution of array with unpacked struct elements: "
                        << invarp->prettyNameQ() << ".");
                return;
            }
        }

        // If the lhs var is a port, then we need to create ports for
        // the output (__out) and output enable (__en) signals. The
        // original port gets converted to an input. Don't tristate expand
        // if this is the top level so that we can force the final
        // tristate resolution at the top.
        // Top-level inouts are also expanded for pinsInoutEnables() or library generation.
        // Resolution is then performed by the caller or the library's SV wrapper.
        // Interface tristate vars skip port conversion (they use contribution vars instead).
        AstVar* envarp = nullptr;
        AstVar* outvarp = nullptr;  // __out
        AstVar* lhsp = invarp;  // Variable to assign drive-value to (<in> or __out)
        bool enFromParent = false;  // __en is driven by the instantiating module
        const bool isTopInout = !isIfaceTri && (invarp->direction() == VDirection::INOUT)
                                && invarp->isIO() && nodep->isTop();
        if (!isIfaceTri) {
            if (((v3Global.opt.pinsInoutEnables() || !v3Global.opt.libCreate().empty())
                 && isTopInout)
                || (!nodep->isTop() && invarp->isIO())) {
                // This var becomes an input
                invarp->varType2In();  // convert existing port to type input
                // Create an output port (__out)
                outvarp = getCreateOutVarp(invarp, isTopInout);
                outvarp->varType2Out();
                lhsp = outvarp;  // Must assign to __out, not to normal input signal
                UINFO(9, "     TRISTATE propagates up with " << lhsp);
                // Create an output enable port (__en)
                // May already be created if have foo === 1'bz somewhere
                envarp = getCreateEnVarp(invarp, isTopInout);  // dir set in visit(AstPin*)
                enFromParent = !invarp->declDirection().isWritable();
                outvarp->user1p(envarp);
                m_varAux(outvarp).pullp = m_varAux(invarp).pullp;  // AstPull* propagation
                m_varAux(outvarp).bitPulls
                    = m_varAux(invarp).bitPulls;  // Per-bit pull propagation
                if (m_varAux(invarp).pullp) UINFO(9, "propagate pull to " << outvarp);
                if (!m_varAux(invarp).bitPulls.empty()) {
                    UINFO(9, "propagate per-bit pulls to " << outvarp);
                }
            } else if (invarp->user1p()) {
                envarp = VN_AS(invarp->user1p(), Var);  // From CASEEQ, foo === 1'bz
            }
        }

        AstNodeExpr* orp = nullptr;
        AstNodeExpr* enp = nullptr;

        // Build the strength and pull equations for one packed element, then wrap them in
        // one loop per unpacked dimension.
        ArrayResolution resolution;
        AstNodeDType* elementDTypep = invarp->dtypep();
        while (const AstUnpackArrayDType* const arrayp
               = VN_CAST(elementDTypep->skipRefp(), UnpackArrayDType)) {
            AstVar* const indexp = newTristateTemp(invarp->fileline(), invarp->findUInt32DType());
            indexp->usedLoopIdx(true);
            resolution.m_dimensions.push_back(
                ArrayDimension{indexp, static_cast<uint32_t>(arrayp->elementsConst())});
            elementDTypep = arrayp->subDTypep();
        }

        std::sort(refsp->begin(), refsp->end(), [](const RefStrength& a, const RefStrength& b) {
            return a.m_strength > b.m_strength;
        });

        RefStrengthVec::iterator beginStrength = refsp->begin();
        while (beginStrength != refsp->end()) {
            RefStrengthVec::iterator endStrength = beginStrength + 1;
            while (endStrength != refsp->end()
                   && endStrength->m_strength == beginStrength->m_strength)
                ++endStrength;

            FileLine* const fl = beginStrength->m_varrefp->fileline();
            // For interface tristate vars, uniquify strength var names by including the
            // interface instance path, since multiple interface instances may have
            // identically-named tristate signals (e.g. io_ifc.d and io_ifc_mc.d both
            // create d__strong in the driving module)
            string strengthPrefix;
            if (isIfaceTri && !ifaceDottedPath.empty()) {
                // __DOT__ cannot appear in an encoded user name, so g.u_if and g_u_if differ
                strengthPrefix = VString::replaceSubstr(ifaceDottedPath, ".", "__DOT__") + "__";
            }
            const string strengthVarName
                = strengthPrefix + lhsp->name() + "__" + beginStrength->m_strength.ascii();

            const bool hasFixed
                = std::any_of(beginStrength, endStrength, [](const RefStrength& rs) {
                      return rs.m_selection.m_selectp != nullptr;
                  });
            AstNodeDType* const strengthDTypep = hasFixed ? invarp->dtypep() : elementDTypep;

            // var__strength variable
            AstVar* const varStrengthp = new AstVar{fl, VVarType::MODULETEMP, strengthVarName,
                                                    strengthDTypep};  // 2-state ok; sep enable
            varStrengthp->setDfgTriLowered();
            UINFO(9, "       newstrength " << varStrengthp);
            nodep->addStmtsp(varStrengthp);

            // var__strength__en variable
            AstVar* const enVarStrengthp = new AstVar{
                fl, VVarType::MODULETEMP, strengthVarName + "__en", strengthDTypep};  // 2-state ok
            enVarStrengthp->setDfgTriLowered();
            UINFO(9, "       newenstrength " << enVarStrengthp);
            nodep->addStmtsp(enVarStrengthp);

            aggregateTriSameStrength(nodep, varStrengthp, enVarStrengthp, beginStrength,
                                     endStrength, resolution);

            AstNodeExpr* exprCurrentStrengthp
                = hasFixed ? newTristateElementRef(fl, varStrengthp, VAccess::READ, resolution)
                           : new AstVarRef{fl, varStrengthp, VAccess::READ};
            if (enp) {
                // If weaker driver should be overwritten by a stronger, replace its value with z
                exprCurrentStrengthp = new AstAnd{fl, exprCurrentStrengthp,
                                                  new AstNot{fl, enp->cloneTreePure(false)}};
            }
            orp = orp ? new AstOr{fl, orp, exprCurrentStrengthp} : exprCurrentStrengthp;

            AstNodeExpr* const enVarStrengthRefp
                = hasFixed ? newTristateElementRef(fl, enVarStrengthp, VAccess::READ, resolution)
                           : new AstVarRef{fl, enVarStrengthp, VAccess::READ};

            enp = enp ? new AstOr{fl, enp, enVarStrengthRefp} : enVarStrengthRefp;

            beginStrength = endStrength;
        }

        // For interface tristate vars, store per-module contributions for later combining.
        // The interface module owns the contribution vars; resolution happens in
        // combineIfaceContribs() after all modules are processed.
        if (isIfaceTri) {
            // This net intentionally has multiple contributors; DFG should not emit
            // MULTIDRIVEN warnings for this lowered tristate pattern.
            invarp->setDfgAllowMultidriveTri();
            AstNodeModule* const ifaceModp = varOwnerp(invarp);
            UASSERT_OBJ(ifaceModp, invarp, "Interface tristate var has no parent module");
            const int contribIdx = static_cast<int>(m_ifaceContribs[invarp].size());
            FileLine* const fl = invarp->fileline();

            // Create contribution vars in the interface module
            AstVar* const contribOutp = new AstVar{
                fl, VVarType::MODULETEMP, invarp->name() + "__out" + cvtToStr(contribIdx), invarp};
            contribOutp->setDfgTriLowered();
            UINFO(9, "       iface contribOut " << contribOutp);
            ifaceModp->addStmtsp(contribOutp);

            AstVar* const contribEnp = new AstVar{
                fl, VVarType::MODULETEMP, invarp->name() + "__en" + cvtToStr(contribIdx), invarp};
            contribEnp->setDfgTriLowered();
            UINFO(9, "       iface contribEn " << contribEnp);
            ifaceModp->addStmtsp(contribEnp);

            // If the driving module accesses the interface through a modport,
            // add the new contribution vars to the modport so VarXRefs
            // can be resolved by V3LinkDot through the modport path.
            if (ifaceModportp) {
                UINFO(9, "       adding to modport " << ifaceModportp->name());
                addModportVarRefIfMissing(ifaceModportp, contribOutp, VDirection::OUTPUT);
                addModportVarRefIfMissing(ifaceModportp, contribEnp, VDirection::OUTPUT);
            }

            // Assign drive value and enable to contribution vars.
            // External drivers use VarXRef; local drivers use VarRef.
            {
                AstNodeVarRef* const lhsp
                    = ifaceDottedPath.empty()
                          ? static_cast<AstNodeVarRef*>(
                                new AstVarRef{fl, contribOutp, VAccess::WRITE})
                          : static_cast<AstNodeVarRef*>(
                                new AstVarXRef{fl, contribOutp, ifaceDottedPath, VAccess::WRITE});
                AstAssignW* const assp = new AstAssignW{fl, lhsp, orp};
                assp->user2Or(U2_BOTH);
                nodep->addStmtsp(new AstAlways{assp});
            }
            {
                AstNodeVarRef* const lhsp
                    = ifaceDottedPath.empty()
                          ? static_cast<AstNodeVarRef*>(
                                new AstVarRef{fl, contribEnp, VAccess::WRITE})
                          : static_cast<AstNodeVarRef*>(
                                new AstVarXRef{fl, contribEnp, ifaceDottedPath, VAccess::WRITE});
                AstAssignW* const assp = new AstAssignW{fl, lhsp, enp};
                assp->user2Or(U2_BOTH);
                nodep->addStmtsp(new AstAlways{assp});
            }

            m_ifaceContribs[invarp].push_back({contribEnp, contribOutp});
            return;
        }

        // Apply pull formula: final = orp | (~enp & pull_value)
        // Always run at top level (!outvarp) so that the strength-enable expression (enp)
        // is consumed into orp even when no pull is present; pull_value is then all-zeros
        // so this is semantically a no-op but it links enp into the tree.
        // Also run at intermediate levels when there's a pull, so the pull is baked into
        // the contribution flowing up the hierarchy.
        const AuxAstVar& aux = m_varAux(lhsp);
        const bool hasPull = aux.pullp || !aux.bitPulls.empty();
        if (!outvarp || hasPull) {
            AstNodeExpr* undrivenp;
            if (envarp) {
                FileLine* const fl = envarp->fileline();
                undrivenp
                    = new AstNot{fl, newTristateElementRef(fl, envarp, VAccess::READ, resolution)};
            } else if (enp) {
                undrivenp = new AstNot{enp->fileline(), enp};
                enp = nullptr;  // moved into undrivenp
            } else {
                undrivenp = newAllZerosOrOnes(elementDTypep, true);  // LCOV_EXCL_LINE
            }

            FileLine* const fl = invarp->fileline();
            AstConst* const pullValuep = newPullValue(lhsp, elementDTypep->width());
            undrivenp = new AstAnd{fl, undrivenp, pullValuep};
            orp = orp ? new AstOr{fl, orp, undrivenp} : undrivenp;
        }

        if (enFromParent) {
            // Only pullup/pulldown drivers exist, so the local enable is unused
            VL_DO_DANGLING(enp->deleteTree(), enp);
        } else if (envarp) {
            // Ensure enp is valid (pullup/pulldown only = no active driver)
            if (!enp) enp = newAllZerosOrOnes(elementDTypep, false);
            AstNodeExpr* const enLhsp
                = newTristateElementRef(envarp->fileline(), envarp, VAccess::WRITE, resolution);
            addTristateResolutionAssign(enLhsp, enp, resolution);
        }

        // __out (child) or <in> (parent) = drive-value expression
        FileLine* const fl = lhsp->fileline();
        AstNodeExpr* const lhsRefp = newTristateElementRef(fl, lhsp, VAccess::WRITE, resolution);
        if (!isIfaceTri && !invarp->isIO() && m_aliasMap.count(invarp)) {
            AstNodeExpr* basep = lhsRefp;
            while (AstNodeExpr* const fromp = selectFromp(basep)) basep = fromp;
            m_aliasTriLhs.emplace(invarp, VN_AS(basep, VarRef));
        }
        addTristateResolutionAssign(lhsRefp, orp, resolution);
        if (resolution.m_stmtsp) {
            AstNodeStmt* const stmtsp
                = AstNode::addNext(resolution.m_strengthsp, newTristateArrayLoops(fl, resolution));
            nodep->addStmtsp(new AstAlways{fl, VAlwaysKwd::ALWAYS_COMB, nullptr, stmtsp});
        }

        // If this is a top-level inout, make sure that the INOUT pins get __en and __out
        if ((v3Global.opt.pinsInoutEnables() || !v3Global.opt.libCreate().empty()) && isTopInout) {
            if (envarp) {
                envarp->primaryIO(true);
                envarp->direction(VDirection::OUTPUT);
                envarp->protect(invarp->protect());
            }
            if (outvarp) {
                outvarp->primaryIO(true);
                outvarp->direction(VDirection::OUTPUT);
                outvarp->protect(invarp->protect());
            }
            if (!v3Global.opt.libCreate().empty()) {
                const int id = ++m_unique;
                invarp->libInoutId(id);
                outvarp->libInoutId(id);
                envarp->libInoutId(id);
                envarp->libInoutEnable(true);
            }
        }
    }

    bool isOnlyAssignmentIsToLhsVar(const AstAssignW* const nodep) {
        if (const AstVarRef* const varRefp = VN_CAST(nodep->lhsp(), VarRef)) {
            auto foundIt = m_assigns.find(varRefp->varp());
            if (foundIt != m_assigns.end()) {
                auto const& assignsToVar = foundIt->second;
                if (assignsToVar.size() == 1 && assignsToVar[0] == nodep) return true;
            }
        }
        return false;
    }

    void addToAssignmentList(AstAssignW* nodep) {
        if (AstVarRef* const varRefp = VN_CAST(nodep->lhsp(), VarRef)) {
            if (varRefp->varp()->isNet()) {
                m_assigns[varRefp->varp()].push_back(nodep);
            } else if (nodep->strengthSpecp()) {
                nodep->strengthSpecp()->unlinkFrBack()->deleteTree();
            }
        } else if (AstVarRef* const varRefp = VN_CAST(nodep->lhsp()->baseFromp(true), VarRef)) {
            if (varRefp->varp()->isWiredNet()) { m_assigns[varRefp->varp()].push_back(nodep); }
        } else if (nodep->strengthSpecp()) {
            nodep->v3warn(E_UNSUPPORTED,
                          "Unsupported: Assignments with signal strength with LHS of type: "
                              << nodep->lhsp()->prettyTypeNameQ());
        }
    }

    uint8_t getStrength(const AstAssignW* const nodep, bool value) {
        if (AstStrengthSpec* const strengthSpecp = nodep->strengthSpecp()) {
            return value ? strengthSpecp->strength1() : strengthSpecp->strength0();
        }
        return VStrength::STRONG;  // default strength is strong
    }

    bool assignmentOfValueOnAllBits(const AstAssignW* const nodep, bool value) {
        if (const AstConst* const constp = VN_CAST(nodep->rhsp(), Const)) {
            const V3Number num = constp->num();
            return value ? num.isEqAllOnes() : num.isEqZero();
        }
        return false;
    }

    AstAssignW* getStrongestAssignmentOfValue(const Assigns& assigns, bool value) {
        auto maxIt = std::max_element(
            assigns.begin(), assigns.end(), [&](const AstAssignW* ap, const AstAssignW* bp) {
                const bool valuesOnRhsA = assignmentOfValueOnAllBits(ap, value);
                const bool valuesOnRhsB = assignmentOfValueOnAllBits(bp, value);
                if (!valuesOnRhsA) return valuesOnRhsB;
                if (!valuesOnRhsB) return false;
                return getStrength(ap, value) < getStrength(bp, value);
            });
        // If not all assignments have const with all bits equal to value on the RHS,
        // std::max_element will return one of them anyway, so it has to be checked before
        // returning
        return assignmentOfValueOnAllBits(*maxIt, value) ? *maxIt : nullptr;
    }

    bool isAssignmentNotStrongerThanStrength(const AstAssignW* assignp, uint8_t strength) {
        // If the value of the RHS is known and has all bits equal, only strength corresponding to
        // its value is taken into account. In opposite case, both strengths are compared.
        const uint8_t strength0 = getStrength(assignp, 0);
        const uint8_t strength1 = getStrength(assignp, 1);
        return (strength0 <= strength && strength1 <= strength)
               || (strength0 <= strength && assignmentOfValueOnAllBits(assignp, 0))
               || (strength1 <= strength && assignmentOfValueOnAllBits(assignp, 1));
    }

    AstNodeExpr* newMergeExpr(AstNodeExpr* const lhsp, AstNodeExpr* const rhsp, FileLine* const fl,
                              bool isWor) {
        AstNodeExpr* exprp = nullptr;
        if (isWor)
            exprp = new AstOr{fl, lhsp, rhsp};
        else
            exprp = new AstAnd{fl, lhsp, rhsp};
        return exprp;
    }

    void mergeWiredNetsAssignments() {
        // Support for WOR/TRIOR/WAND/TRIAND, by merging the Assignments for the
        // same Net (merge by or for WOR/TIOR and merge by and for WAND/TRIAND).
        // Only assignments with the same LHS (e.g. the same bit select) are merged.
        for (auto& varpAssigns : m_assigns) {
            Assigns& assigns = varpAssigns.second;
            if (assigns.size() <= 1) continue;
            AstVar* const varp = varpAssigns.first;
            if (!varp->isWiredNet()) continue;
            // First assignment seen for each distinct LHS, which receives the merged RHS
            std::unordered_map<VNRef<AstNodeExpr>, AstAssignW*> firstByLhs;
            Assigns firstps;
            for (AstAssignW* assignp : assigns) {
                const auto pair = firstByLhs.emplace(*assignp->lhsp(), assignp);
                if (pair.second) {
                    firstps.push_back(assignp);
                    continue;
                }
                AstAssignW* const firstp = pair.first->second;
                firstp->rhsp(newMergeExpr(firstp->rhsp()->unlinkFrBack(),
                                          assignp->rhsp()->unlinkFrBack(), firstp->fileline(),
                                          varp->isWor()));
                VL_DO_DANGLING(pushDeletep(assignp->unlinkFrBack()), assignp);
            }
            assigns = std::move(firstps);
        }
    }

    void removeNotStrongerAssignments(Assigns& assigns, const AstAssignW* strongestp,
                                      uint8_t greatestKnownStrength) {
        // Weaker assignments are these assignments that can't change the final value of the net.
        // They can be safely removed. Assignments of the same strength are also removed, because
        // duplicates aren't needed. One problem is with 2 assignments of different values and
        // equal strengths. It should result in assignment of x value, but these values aren't
        // supported now.
        auto removedIt = std::remove_if(assigns.begin(), assigns.end(), [&](AstAssignW* assignp) {
            if (assignp == strongestp) return false;
            if (isAssignmentNotStrongerThanStrength(assignp, greatestKnownStrength)) {
                // Vertices corresponding to nodes from removed assignment's subtree have to be
                // removed.
                m_tgraph.deleteVerticesFromSubtreeRecurse(assignp);
                VL_DO_DANGLING(pushDeletep(assignp->unlinkFrBack()), assignp);
                return true;
            }
            return false;
        });
        assigns.erase(removedIt, assigns.end());
    }

    void removeAssignmentsNotStrongerThanUniformConstant() {
        // If a stronger assignment of a constant with all bits equal to the same
        // value (0 or 1), is found, all weaker assignments can be safely removed.
        for (auto& varpAssigns : m_assigns) {
            Assigns& assigns = varpAssigns.second;
            if (assigns.size() <= 1) continue;
            if (varpAssigns.first->isWiredNet()) continue;
            const AstAssignW* const strongest0p = getStrongestAssignmentOfValue(assigns, 0);
            const AstAssignW* const strongest1p = getStrongestAssignmentOfValue(assigns, 1);
            const AstAssignW* strongestp = nullptr;
            uint8_t greatestKnownStrength = 0;
            const auto getIfStrongest
                = [&](const AstAssignW* const strongestCandidatep, bool value) {
                      if (!strongestCandidatep) return;
                      const uint8_t strength = getStrength(strongestCandidatep, value);
                      if (strength >= greatestKnownStrength) {
                          greatestKnownStrength = strength;
                          strongestp = strongestCandidatep;
                      }
                  };
            getIfStrongest(strongest0p, 0);
            getIfStrongest(strongest1p, 1);

            if (strongestp) {
                removeNotStrongerAssignments(assigns, strongestp, greatestKnownStrength);
            }
        }
    }

    void removeAssignmentsNotStrongerThanNonTristate() {
        // Similar function as removeAssignmentsNotStrongerThanUniformConstant, but here the
        // assignments that have strength not stronger than the strongest assignment with
        // non-tristate RHS are removed. Strengths are compared according to their smaller values,
        // because the values of RHSs are unknown. (Assignments not stronger than strongest
        // constant are already removed.)
        for (auto& entry : m_assigns) {
            Assigns& assigns = entry.second;
            if (assigns.size() <= 1) continue;
            if (entry.first->isWiredNet()) continue;
            const AstAssignW* strongestp = nullptr;
            uint8_t greatestKnownStrength = 0;
            for (const AstAssignW* const assignp : assigns) {
                if (m_tgraph.isTristate(assignp)) continue;
                const uint8_t strength
                    = std::min(getStrength(assignp, 0), getStrength(assignp, 1));
                if (!strongestp || strength > greatestKnownStrength) {
                    strongestp = assignp;
                    greatestKnownStrength = strength;
                }
            }
            if (strongestp)
                removeNotStrongerAssignments(assigns, strongestp, greatestKnownStrength);
        }
    }

    // VISITORS
    void visit(AstConst* nodep) override {
        UINFO(9, dbgState() << nodep);
        if (m_graphing) {
            if (!m_alhs && nodep->num().hasZ()) {
                const AstNode* const parentp = nodep->firstAbovep();
                const bool ordinaryComparison = VN_IS(parentp, Eq) || VN_IS(parentp, Neq)
                                                || VN_IS(parentp, Lt) || VN_IS(parentp, LtS)
                                                || VN_IS(parentp, Lte) || VN_IS(parentp, LteS)
                                                || VN_IS(parentp, Gt) || VN_IS(parentp, GtS)
                                                || VN_IS(parentp, Gte) || VN_IS(parentp, GteS);
                // In ordinary comparisons, literal Z is a value, not a tristate driver.
                if (!ordinaryComparison) m_tgraph.setTristate(nodep);
            }
        } else {
            // Detect any Z consts and convert them to 0's with an enable that is also 0.
            if (m_alhs && nodep->user1p()) {
                // A pin with 1'b0 or similar connection results in an assign with constant on LHS
                // due to the pinReconnectSimple call in visit AstPin.
                // We can ignore the output override by making a temporary
                AstVar* const varp = getCreateUnconnVarp(nodep, nodep->dtypep());
                AstNode* const newp = new AstVarRef{nodep->fileline(), varp, VAccess::WRITE};
                UINFO(9, " const->" << newp);
                nodep->replaceWith(newp);
                VL_DO_DANGLING(pushDeletep(nodep), nodep);
            } else if (m_tgraph.isTristate(nodep)) {
                m_tgraph.didProcess(nodep);
                FileLine* const fl = nodep->fileline();
                AstConst* const enp = getNonZConstp(nodep);
                V3Number num1{nodep, nodep->width()};
                num1.opAnd(nodep->num(), enp->num());  // 01X->01X, Z->0
                AstConst* const newconstp = new AstConst{fl, num1};
                nodep->replaceWith(newconstp);
                VL_DO_DANGLING(pushDeletep(nodep), nodep);
                newconstp->user1p(enp);  // Propagate up constant with non-Z bits as 1
            }
        }
    }

    AstNodeStmt* iterateWithSamples(AstNodeExpr* const exprp) {
        VL_RESTORER(m_rhsSamplesp);
        m_rhsSamplesp = nullptr;
        iterateAndNextNull(exprp);
        return m_rhsSamplesp;
    }

    void visit(AstCond* nodep) override {
        if (m_graphing) {
            iterateChildren(nodep);
            if (m_alhs) {
                associateLogic(nodep, nodep->thenp());
                associateLogic(nodep, nodep->elsep());
            } else {
                associateLogic(nodep->thenp(), nodep);
                associateLogic(nodep->elsep(), nodep);
            }
        } else {
            if (m_alhs && nodep->user1p()) {
                nodep->v3warn(E_UNSUPPORTED,
                              "Unsupported LHS tristate construct: " << nodep->prettyTypeNameQ());
                return;
            }
            iterateAndNextNull(nodep->condp());
            AstNodeStmt* const thenSamplesp = iterateWithSamples(nodep->thenp());
            AstNodeStmt* const elseSamplesp = iterateWithSamples(nodep->elsep());
            UINFO(9, dbgState() << nodep);
            // Generate the new output enable signal for this cond if either
            // expression 1 or 2 have an output enable '__en' signal. If the
            // condition has an enable, not sure what to do, so generate an
            // error.
            AstNodeExpr* const condp = nodep->condp();
            if (condp->user1p()) {
                condp->v3warn(E_UNSUPPORTED, "Unsupported: don't know how to deal with "
                                             "tristate logic in the conditional expression");
            }
            AstNodeExpr* const thenp = nodep->thenp();
            AstNodeExpr* const elsep = nodep->elsep();
            if (thenp->user1p() || elsep->user1p()) {  // else no tristates
                m_tgraph.didProcess(nodep);
                // Data and enable must take the same branch, even if the index changes the
                // condition.
                if (thenSamplesp || elseSamplesp || !condp->isPure()) {
                    m_rhsSamplesp = AstNode::addNext(m_rhsSamplesp, newTristateSample(condp));
                }
                if (thenSamplesp || elseSamplesp) {
                    AstIf* const ifp
                        = new AstIf{nodep->fileline(), nodep->condp()->cloneTreePure(false),
                                    thenSamplesp, elseSamplesp};
                    m_rhsSamplesp = AstNode::addNext(m_rhsSamplesp, ifp);
                }
                AstNodeExpr* const en1p = getEnp(thenp);
                AstNodeExpr* const en2p = getEnp(elsep);
                // The output enable of a cond is a cond of the output enable of the
                // two expressions with the same conditional.
                AstNodeExpr* const enp = new AstCond{
                    nodep->fileline(), nodep->condp()->cloneTreePure(false), en1p, en2p};
                UINFO(9, "       newcond " << enp);
                nodep->user1p(enp);  // propagate up COND(lhsp->enable, rhsp->enable)
                if (thenp->user1p() && !thenp->user1p()->backp()) pushDeletep(thenp->user1p());
                if (elsep->user1p() && !elsep->user1p()->backp()) pushDeletep(elsep->user1p());
                thenp->user1p(nullptr);
                elsep->user1p(nullptr);
            }
        }
    }

    void visit(AstExprStmt* nodep) override {
        {
            // Not an lvalue, so on an LHS only as an index, which is read
            VL_RESTORER(m_alhs);
            m_alhs = false;
            iterateChildren(nodep);
        }
        if (m_graphing) {
            associateLogic(nodep->resultp(), nodep);
        } else if (nodep->resultp()->user1p()) {
            nodep->user1p(getEnp(nodep->resultp()));
            nodep->resultp()->user1p(nullptr);
            m_tgraph.didProcess(nodep);
        }
    }

    void visit(AstCvtUnpackToUnpack* nodep) override {
        iterateChildren(nodep);
        if (m_graphing) {
            associateLogic(nodep->fromp(), nodep);
        } else if (nodep->fromp()->user1p()) {
            nodep->user1p(new AstCvtUnpackToUnpack{nodep->fileline(), getEnp(nodep->fromp()),
                                                   nodep->dtypep()});
            nodep->fromp()->user1p(nullptr);
            m_tgraph.didProcess(nodep);
        }
    }

    void visit(AstArraySel* nodep) override {
        if (!m_alhs) {
            iterateChildren(nodep);
            AstNodeExpr* const fromp = nodep->fromp();
            if (m_graphing) {
                associateLogic(fromp, nodep);
            } else if (fromp->user1p()) {
                nodep->user1p(newArrayEnable(nodep, getEnp(fromp)));
                m_tgraph.didProcess(nodep);
            }
            return;
        }

        AstNodeExpr* const fromp = nodep->fromp();
        if (m_graphing) associateLogic(nodep, fromp);
        {
            VL_RESTORER(m_alhs);
            m_alhs = false;
            iterateAndNextNull(nodep->bitp());
        }
        if (!m_graphing && nodep->user1p()) {
            FileLine* const fl = nodep->fileline();
            const bool procedural = m_assignEnps.count(m_assignp);
            if (procedural && !m_assignp->timingControlp() && !VN_IS(nodep->bitp(), Const)) {
                // Evaluate the lowered index once before cloning the procedural LHS for enables.
                m_assignp->addHereThisAsNext(newTristateSample(nodep->bitp()));
            }
            AstNodeExpr* const enp = VN_AS(nodep->user1p(), NodeExpr);
            nodep->user1p(nullptr);
            // The procedural LHS projection already applies the selection to the enable.
            if (procedural || m_arraySelectionp) {
                fromp->user1p(enp);
            } else {
                AstVar* const varp = newTristateTemp(fl, fromp->dtypep());
                AstArraySel* const lhsp
                    = new AstArraySel{fl, new AstVarRef{fl, varp, VAccess::WRITE},
                                      nodep->bitp()->cloneTreePure(false)};
                fromp->user1p(newArrayDeposit(varp, new AstAssign{fl, lhsp, enp}));
            }
            m_tgraph.didProcess(nodep);
        }
        iterateAndNextNull(fromp);
    }

    void visit(AstSliceSel* nodep) override {
        AstNodeExpr* const fromp = nodep->fromp();
        if (!m_graphing && m_alhs && nodep->user1p()) {
            AstNodeExpr* const enp = VN_AS(nodep->user1p(), NodeExpr);
            if (m_assignEnps.count(m_assignp) || m_arraySelectionp) {
                fromp->user1p(enp);
            } else {
                FileLine* const fl = nodep->fileline();
                AstVar* const varp = newTristateTemp(fl, fromp->dtypep());
                AstSliceSel* const lhsp
                    = newSliceSelect(nodep, new AstVarRef{fl, varp, VAccess::WRITE});
                fromp->user1p(newArrayDeposit(varp, new AstAssign{fl, lhsp, enp}));
            }
            nodep->user1p(nullptr);
            m_tgraph.didProcess(nodep);
        }
        iterateAndNextNull(fromp);
        if (m_graphing) {
            if (m_alhs) {
                associateLogic(nodep, fromp);
            } else {
                associateLogic(fromp, nodep);
            }
        } else if (!m_alhs && fromp->user1p()) {
            nodep->user1p(newSliceSelect(nodep, materializeArrayOperand(getEnp(fromp))));
            m_tgraph.didProcess(nodep);
        }
    }

    void visit(AstSel* nodep) override {
        if (m_graphing) {
            iterateChildren(nodep);
            if (m_alhs) {
                associateLogic(nodep, nodep->fromp());
            } else {
                associateLogic(nodep->fromp(), nodep);
            }
        } else {
            if (m_alhs) {
                UINFO(9, dbgState() << nodep);
                if (nodep->user1p()) {
                    // Form a "deposit" instruction.  Would be nicer if we made this a new AST type
                    AstNodeExpr* const newp
                        = newEnableDeposit(nodep, VN_AS(nodep->user1p(), NodeExpr));
                    nodep->fromp()->user1p(newp);  // Push to varref (etc)
                    UINFOTREE(9, newp, "", "assign-sel");
                    m_tgraph.didProcess(nodep);
                }
                iterateChildren(nodep);
            } else {
                iterateChildren(nodep);
                UINFO(9, dbgState() << nodep);
                if (nodep->lsbp()->user1p()) {
                    nodep->v3warn(E_UNSUPPORTED, "Unsupported RHS tristate construct: "
                                                     << nodep->prettyTypeNameQ());
                }
                if (nodep->fromp()->user1p()) {  // SEL(VARREF, lsb)
                    AstNodeExpr* const en1p = getEnp(nodep->fromp());
                    AstNodeExpr* const enp
                        = new AstSel{nodep->fileline(), en1p, nodep->lsbp()->cloneTreePure(true),
                                     nodep->widthConst()};
                    UINFO(9, "       newsel " << enp);
                    nodep->user1p(enp);  // propagate up SEL(fromp->enable, value)
                    m_tgraph.didProcess(nodep);
                }
            }
        }
    }

    void iterateLhs(AstNodeExpr* const lhsp) {
        // Each operand of a concatenation can drive a different array element.
        const ArraySelection selection = lhsp->user1p() && VN_IS(m_assignp, AssignW)
                                             ? fixedArraySelection(lhsp)
                                             : ArraySelection{};
        VL_RESTORER(m_arraySelectionp);
        m_arraySelectionp = selection.m_selectp ? &selection : nullptr;
        iterateAndNextNull(lhsp);
    }

    void visit(AstNodeStream* nodep) override {
        if (!nodep->lhsp()->dtypep()->skipRefp()->isIntegralOrPacked()) {
            visit(static_cast<AstNode*>(nodep));
            return;
        }
        if (m_graphing) {
            iterateChildren(nodep);
            if (m_alhs) {
                associateLogic(nodep, nodep->lhsp());
            } else {
                associateLogic(nodep->lhsp(), nodep);
            }
        } else {
            if (!m_alhs) iterateChildren(nodep);
            AstNodeExpr* const sourcep = m_alhs ? nodep : nodep->lhsp();
            AstNodeExpr* const targetp = m_alhs ? nodep->lhsp() : nodep;
            if (sourcep->user1p()) {
                // Keep the data stream on the LHS for V3Const to lower after this pass.
                // Permute the enable as a whole vector instead of splitting it into bits.
                AstNodeExpr* enp = getEnp(sourcep);
                sourcep->user1p(nullptr);
                if (VN_IS(nodep, StreamL)) {
                    enp = new AstStreamL{nodep->fileline(), enp,
                                         nodep->rhsp()->cloneTreePure(false)};
                }
                targetp->user1p(enp);
                m_tgraph.didProcess(nodep);
            }
            if (m_alhs) {
                iterateLhs(nodep->lhsp());
                iterateAndNextNull(nodep->rhsp());
            }
        }
    }

    void visit(AstConcat* nodep) override {
        if (m_graphing) {
            iterateChildren(nodep);
            if (m_alhs) {
                associateLogic(nodep, nodep->lhsp());
                associateLogic(nodep, nodep->rhsp());
            } else {
                associateLogic(nodep->lhsp(), nodep);
                associateLogic(nodep->rhsp(), nodep);
            }
        } else {
            if (m_alhs) {
                UINFO(9, dbgState() << nodep);
                if (nodep->user1p()) {
                    // Each half of the concat gets a select of the enable expression
                    AstNodeExpr* const enp = VN_AS(nodep->user1p(), NodeExpr);
                    nodep->user1p(nullptr);
                    nodep->lhsp()->user1p(new AstSel{nodep->fileline(), enp->cloneTreePure(true),
                                                     nodep->rhsp()->width(),
                                                     nodep->lhsp()->width()});
                    nodep->rhsp()->user1p(
                        new AstSel{nodep->fileline(), enp, 0, nodep->rhsp()->width()});
                    m_tgraph.didProcess(nodep);
                }
                iterateLhs(nodep->lhsp());
                iterateLhs(nodep->rhsp());
            } else {
                iterateChildren(nodep);
                UINFO(9, dbgState() << nodep);
                // Generate the new output enable signal, just as a concat
                // identical to the data concat
                AstNodeExpr* const expr1p = nodep->lhsp();
                AstNodeExpr* const expr2p = nodep->rhsp();
                if (expr1p->user1p() || expr2p->user1p()) {  // else no tristates
                    m_tgraph.didProcess(nodep);
                    AstNodeExpr* const en1p = getEnp(expr1p);
                    AstNodeExpr* const en2p = getEnp(expr2p);
                    AstNodeExpr* const enp = new AstConcat{nodep->fileline(), en1p, en2p};
                    UINFO(9, "       newconc " << enp);
                    nodep->user1p(enp);  // propagate up CONCAT(lhsp->enable, rhsp->enable)
                    expr1p->user1p(nullptr);
                    expr2p->user1p(nullptr);
                }
            }
        }
    }

    AstNodeExpr* takeArrayItemEnable(AstNodeExpr* const valuep) {
        AstNode* const oldEnp = valuep->user1p();
        AstNodeExpr* const enp = getEnp(valuep);
        if (oldEnp && oldEnp != enp) pushDeletep(oldEnp);
        valuep->user1p(nullptr);
        return enp;
    }

    void visit(AstConsArray* nodep) override {
        const bool propagates = m_graphing ? m_logicp != nullptr : m_tgraph.feedsTri(nodep);
        if (m_alhs || !propagates) {
            if (!m_graphing && m_tgraph.isTristate(nodep)) m_tgraph.didProcess(nodep);
            visit(static_cast<AstNode*>(nodep));
            return;
        }

        bool hasEnable = false;
        if (nodep->defaultp()) {
            iterateAndNextNull(nodep->defaultp());
            if (m_graphing) associateLogic(nodep->defaultp(), nodep);
            hasEnable = nodep->defaultp()->user1p() != nullptr;
        }
        for (AstConsArrayItem* const itemp : VNList<AstConsArrayItem>{nodep->itemsp()}) {
            iterateAndNextNull(itemp->valuep());
            if (m_graphing) associateLogic(itemp->valuep(), nodep);
            hasEnable |= itemp->valuep()->user1p() != nullptr;
        }
        if (m_graphing || !hasEnable) return;

        // Construct the enable array with the same normalized indices and default as the data.
        AstNodeExpr* const defaultp
            = nodep->defaultp() ? takeArrayItemEnable(nodep->defaultp()) : nullptr;
        AstConsArray* const enp = new AstConsArray{nodep->fileline(), nodep->dtypep(), defaultp};
        for (AstConsArrayItem* const itemp : VNList<AstConsArrayItem>{nodep->itemsp()}) {
            enp->valuep(itemp->index(), takeArrayItemEnable(itemp->valuep()));
        }
        nodep->user1p(enp);
        m_tgraph.didProcess(nodep);
    }

    void visit(AstNodeConsItem* nodep) override {
        iterateChildren(nodep);
        // Items outside a tristate unpacked array constructor have no enables.
        if (m_graphing) return;
        if (AstNode* const enp = nodep->valuep()->user1p()) {
            nodep->valuep()->user1p(nullptr);
            VL_DO_DANGLING(pushDeletep(enp), enp);
        }
    }

    void visit(AstBufIf1* nodep) override {
        // For BufIf1, the enable is the LHS expression
        iterateChildren(nodep);
        UINFO(9, dbgState() << nodep);
        if (m_graphing) {
            associateLogic(nodep->rhsp(), nodep);
            m_tgraph.setTristate(nodep);
        } else {
            UINFOTREE(9, nodep->backp(), "", "bufif");
            if (m_alhs) {
                nodep->v3warn(E_UNSUPPORTED,
                              "Unsupported LHS tristate construct: " << nodep->prettyTypeNameQ());
                return;
            }
            m_tgraph.didProcess(nodep);
            AstNodeExpr* const expr1p = nodep->lhsp()->unlinkFrBack();
            AstNodeExpr* const expr2p = nodep->rhsp()->unlinkFrBack();
            AstNodeExpr* enp;
            if (AstNodeExpr* const en2p = VN_AS(expr2p->user1p(), NodeExpr)) {
                enp = new AstAnd{nodep->fileline(), expr1p, en2p};
            } else {
                enp = expr1p;
            }
            expr1p->user1p(nullptr);
            expr2p->user1p(enp);  // Becomes new node
            // Don't need the BufIf any more, can just have the data direct
            nodep->replaceWith(expr2p);
            UINFO(9, "   bufif  datap=" << expr2p);
            UINFO(9, "   bufif  enp=" << enp);
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
        }
    }

    void visitAndOr(AstNodeBiop* nodep, bool isAnd) {
        iterateChildren(nodep);
        UINFO(9, dbgState() << nodep);
        if (m_graphing) {
            associateLogic(nodep->lhsp(), nodep);
            associateLogic(nodep->rhsp(), nodep);
        } else {
            if (m_alhs && nodep->user1p()) {
                nodep->v3warn(E_UNSUPPORTED,
                              "Unsupported LHS tristate construct: " << nodep->prettyTypeNameQ());
                return;
            }
            // ANDs and Z's have issues. Earlier optimizations convert
            // expressions like "(COND) ? 1'bz : 1'b0" to "COND & 1'bz". So we
            // have to define what is means to AND 1'bz with other
            // expressions. I don't think this is spec, but here I take the
            // approach that when one expression is 1, that the Z passes. This
            // makes the COND's work. It is probably better to not perform the
            // conditional optimization if the bits are Z.
            //
            // ORs have the same issues as ANDs. Earlier optimizations convert
            // expressions like "(COND) ? 1'bz : 1'b1" to "COND | 1'bz". So we
            // have to define what is means to OR 1'bz with other
            // expressions. Here I take the approach that when one expression
            // is 0, that is passes the other.
            AstNodeExpr* const expr1p = nodep->lhsp();
            AstNodeExpr* const expr2p = nodep->rhsp();
            if (!expr1p->user1p() && !expr2p->user1p()) {
                return;  // no tristates in either expression, so nothing to do
            }
            m_tgraph.didProcess(nodep);
            AstNodeExpr* en1p = getEnp(expr1p);
            AstNodeExpr* en2p = getEnp(expr2p);
            AstNodeExpr* subexpr1p = expr1p->cloneTreePure(false);
            AstNodeExpr* subexpr2p = expr2p->cloneTreePure(false);
            if (isAnd) {
                subexpr1p = new AstNot{nodep->fileline(), subexpr1p};
                subexpr2p = new AstNot{nodep->fileline(), subexpr2p};
            }
            // The new output enable is en1&en2 | en1&sub1 | en2&sub2, which factors to
            // en1&(en2|sub1) | en2&sub2. That references en1 once and en2 twice. Chained
            // gates (e.g. a many-input primitive) nest on one side, so make the nested
            // (non-leaf) side en1 to keep the enable linear in size.
            if (!en1p->op1p() && en2p->op1p()) {
                std::swap(en1p, en2p);
                std::swap(subexpr1p, subexpr2p);
            }
            // calc new output enable
            AstNodeExpr* const enp = new AstOr{
                nodep->fileline(),
                new AstAnd{nodep->fileline(), en1p, new AstOr{nodep->fileline(), en2p, subexpr1p}},
                new AstAnd{nodep->fileline(), en2p->cloneTree(false), subexpr2p}};
            UINFO(9, "       neweqn " << enp);
            nodep->user1p(enp);
            expr1p->user1p(nullptr);
            expr2p->user1p(nullptr);
        }
    }
    void visit(AstAnd* nodep) override { visitAndOr(nodep, true); }
    void visit(AstOr* nodep) override { visitAndOr(nodep, false); }

    void visitAssign(AstNodeAssign* nodep) {
        VL_RESTORER(m_alhs);
        VL_RESTORER(m_assignp);
        VL_RESTORER(m_currentStrength);
        VL_RESTORER(m_currentDelayp);
        m_assignp = nodep;
        if (VN_IS(nodep->rhsp(), CReset)) return;
        if (AstAssignW* const assignWp = VN_CAST(nodep, AssignW)) {
            m_currentDelayp = VN_CAST(assignWp->timingControlp(), Delay);
        }
        if (m_graphing) {
            if (AstAssignW* assignWp = VN_CAST(nodep, AssignW)) {
                if (assignWp->getLhsNetDelay()) return;
                if (assignWp->timingControlp() && !m_currentDelayp) return;
                // Separate data and enable assignments cannot preserve distinct rise/fall delays.
                if (m_currentDelayp && m_currentDelayp->fallDelay()) return;
                if (!assignWp->timingControlp()) addToAssignmentList(assignWp);
            }

            if (nodep->user2() & U2_GRAPHING) return;
            VL_RESTORER(m_logicp);
            m_logicp = nodep;
            nodep->user2Or(U2_GRAPHING);
            iterateAndNextNull(nodep->rhsp());
            m_alhs = true;
            iterateAndNextNull(nodep->lhsp());
            m_alhs = false;
            associateLogic(nodep->rhsp(), nodep);
            associateLogic(nodep, nodep->lhsp());
        } else {
            if (nodep->user2() & U2_NONGRAPH) {
                return;  // Iterated here, or created assignment to ignore
            }
            nodep->user2Or(U2_NONGRAPH);
            if (AstNodeStmt* const samplesp = iterateWithSamples(nodep->rhsp())) {
                nodep->addHereThisAsNext(samplesp);
            }
            UINFO(9, dbgState() << nodep);
            UINFOTREE(9, nodep, "", "assign");
            if (m_procedurep) {
                UASSERT_OBJ(!VN_IS(nodep, AssignW), nodep,
                            "Continuous assignment inside procedural process");
                AstNodeExpr* const enp
                    = nodep->rhsp()->user1p()
                          ? VN_AS(nodep->rhsp()->user1p(), NodeExpr)->cloneTreePure(false)
                          : newAllZerosOrOnes(nodep->lhsp(), true);
                const bool inserted = m_assignEnps.emplace(nodep, enp).second;
                UASSERT_OBJ(inserted, nodep, "Procedural assignment enable recorded twice");
            }
            // if the rhsp of this assign statement has an output enable driver,
            // then propagate the corresponding output enable assign statement.
            // down the lvalue tree by recursion for eventual attachment to
            // the appropriate output signal's VarRef.
            if (nodep->rhsp()->user1p()) {
                nodep->lhsp()->user1p(nodep->rhsp()->user1p());
                nodep->rhsp()->user1p(nullptr);
                UINFO(9, "   enp<-rhs " << nodep->lhsp()->user1p());
                m_tgraph.didProcess(nodep);
            } else {
                // Non-tristate partial writes still drive only their selected footprint.
                AstNodeExpr* basep = nodep->lhsp();
                while (AstNodeExpr* const fromp = selectFromp(basep)) basep = fromp;
                const AstNodeVarRef* const refp = VN_CAST(basep, NodeVarRef);
                if (basep != nodep->lhsp() && refp && m_tgraph.isTristate(refp->varp())) {
                    nodep->lhsp()->user1p(newAllZerosOrOnes(nodep->lhsp(), true));
                    m_tgraph.didProcess(nodep);
                } else {
                    m_tgraph.didProcess(nodep, true);
                }
            }
            m_alhs = true;  // And user1p() will indicate tristate equation, if any
            const AstAssignW* const assignWp = VN_CAST(nodep, AssignW);
            if (assignWp) {
                if (AstStrengthSpec* const specp = assignWp->strengthSpecp()) {
                    if (specp->strength0() != specp->strength1()) {
                        // Unequal strengths are not a problem if the assignment is the only
                        // assignment to its variable. Unfortunately, m_assigns map stores only
                        // assignments to var. Selects are not inserted, so they may be handled
                        // improperly
                        if (!isOnlyAssignmentIsToLhsVar(assignWp)) {
                            assignWp->v3warn(
                                E_UNSUPPORTED,
                                "Unsupported: Unable to resolve unequal strength specifier");
                        }
                    } else {
                        m_currentStrength = specp->strength0();
                    }
                }
            }
            iterateLhs(nodep->lhsp());
        }
    }
    void visit(AstAssignW* nodep) override { visitAssign(nodep); }
    void visit(AstAssign* nodep) override { visitAssign(nodep); }
    void visit(AstAssignDly* nodep) override { visitAssign(nodep); }

    void visit(AstNodeProcedure* nodep) override {
        VL_RESTORER(m_procedurep);
        const AstAlways* const alwaysp = VN_CAST(nodep, Always);
        m_procedurep = alwaysp && alwaysp->keyword() == VAlwaysKwd::CONT_ASSIGN ? nullptr : nodep;
        iterateChildren(nodep);
        checkUnhandled(nodep);
    }
    void visit(AstAlias* nodep) override {
        VL_RESTORER(m_alhs);
        VL_RESTORER(m_inAlias);
        m_inAlias = true;
        if (m_graphing) {
            if (nodep->user2() & U2_GRAPHING) return;
            m_alhs = true;  // In AstAlias all operands should be considered as lhs
            iterateChildren(nodep);
            for (AstNode* const itemp : nodep->itemspList()) {
                associateLogic(itemp, nodep);
                associateLogic(nodep, itemp);
            }
        } else {
            iterateChildren(nodep);
        }
    }

    void visitCaseEq(AstNodeBiop* nodep, bool neq) {
        if (m_graphing) {
            iterateChildren(nodep);
        } else {
            checkUnhandled(nodep);
            // Unsupported: A === 3'b000 should compare with the enables, but we don't do
            // so at present, we only compare if there is a z in the equation.
            // Otherwise we'd need to attach an enable to every signal, then optimize them
            // away later when we determine the signal has no tristate
            VL_RESTORER(m_rhsSamplesp);
            m_rhsSamplesp = nullptr;
            iterateChildren(nodep);
            UINFO(9, dbgState() << nodep);
            // Constification always moves const to LHS
            AstConst* const constp = VN_CAST(nodep->lhsp(), Const);
            FileLine* const fl = nodep->fileline();
            AstNodeExpr* newp;
            if (constp && constp->user1p()) {
                // 3'b1z0 -> ((3'b101 == in__en) && (3'b100 == in))
                AstNodeExpr* const rhsp = nodep->rhsp();
                rhsp->unlinkFrBack();
                AstNodeExpr* enRhsp;
                if (rhsp->user1p()) {
                    enRhsp = VN_AS(rhsp->user1p(), NodeExpr);
                    rhsp->user1p(nullptr);
                } else {
                    enRhsp = getEnExprBasedOnOriginalp(rhsp);
                }
                newp = new AstLogAnd{fl, new AstEq{fl, VN_AS(constp->user1p(), Const), enRhsp},
                                     // Keep the caseeq if there are X's present
                                     new AstEqCase{fl, new AstConst{fl, constp->num()}, rhsp}};
                constp->user1p(nullptr);
            } else if (constp && nodep->rhsp()->user1p()) {
                constp->unlinkFrBack();
                AstNodeExpr* const rhsp = nodep->rhsp()->unlinkFrBack();
                newp = new AstLogAnd{fl,
                                     new AstEq{fl, newAllZerosOrOnes(constp, false),
                                               VN_AS(rhsp->user1p(), NodeExpr)},
                                     // Keep the caseeq if there are X's present
                                     new AstEqCase{fl, constp, rhsp}};
                rhsp->user1p(nullptr);
            } else {
                checkUnhandled(nodep);
                return;
            }
            if (neq) newp = new AstLogNot{fl, newp};
            // Keep the index evaluation inside any enclosing short-circuit expression.
            if (m_rhsSamplesp) newp = new AstExprStmt{fl, m_rhsSamplesp, newp};
            UINFO(9, "       newceq " << newp);
            UINFOTREE(9, nodep, "", "caseeq-old");
            UINFOTREE(9, newp, "", "caseeq-new");
            nodep->replaceWith(newp);
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
        }
    }
    void visitEqNeqWild(AstNodeBiop* nodep) {
        if (!VN_IS(nodep->rhsp(), Const) && nodep->rhsp()->dtypep()->isFourstate()) {
            nodep->v3warn(E_UNSUPPORTED,
                          "Unsupported: RHS of ==? or !=? is fourstate but not a constant");
            // rhs we want to keep X/Z intact, so otherwise ignore
        }
        iterateAndNextNull(nodep->lhsp());
        if (nodep->lhsp()->user1p()) {
            nodep->v3warn(E_UNSUPPORTED,
                          "Unsupported LHS tristate construct: " << nodep->prettyTypeNameQ());
            return;
        }
    }
    void visit(AstEqCase* nodep) override { visitCaseEq(nodep, false); }
    void visit(AstNeqCase* nodep) override { visitCaseEq(nodep, true); }
    void visit(AstEqWild* nodep) override { visitEqNeqWild(nodep); }
    void visit(AstNeqWild* nodep) override { visitEqNeqWild(nodep); }

    void visit(AstCountBits* nodep) override {
        std::array<bool, 3> dropop;
        dropop[0] = VN_IS(nodep->rhsp(), Const) && VN_AS(nodep->rhsp(), Const)->num().isAnyZ();
        dropop[1] = VN_IS(nodep->thsp(), Const) && VN_AS(nodep->thsp(), Const)->num().isAnyZ();
        dropop[2] = VN_IS(nodep->fhsp(), Const) && VN_AS(nodep->fhsp(), Const)->num().isAnyZ();
        UINFO(4, " COUNTBITS(" << dropop[0] << dropop[1] << dropop[2] << " " << nodep);
        if (m_graphing) {
            iterateAndNextNull(nodep->lhsp());
            if (!dropop[0]) iterateAndNextNull(nodep->rhsp());
            if (!dropop[1]) iterateAndNextNull(nodep->thsp());
            if (!dropop[2]) iterateAndNextNull(nodep->fhsp());
        } else {
            AstNodeExpr* nonXp = nullptr;
            if (!dropop[0]) {
                nonXp = nodep->rhsp();
            } else if (!dropop[1]) {
                nonXp = nodep->thsp();
            } else if (!dropop[2]) {
                nonXp = nodep->fhsp();
            }
            // Replace 'z with non-Z
            if (dropop[0] || dropop[1] || dropop[2]) {
                // Unsupported: A $countones('0) should compare with the enables, but we don't
                // do so at present, we only compare if there is a z in the equation. Otherwise
                // we'd need to attach an enable to every signal, then optimize them away later
                // when we determine the signal has no tristate
                const AstVarRef* const varrefp = VN_CAST(nodep->lhsp(), VarRef);  // Input variable
                if (!varrefp) {
                    nodep->v3warn(E_UNSUPPORTED, "Unsupported LHS tristate construct: "
                                                     << nodep->prettyTypeNameQ());
                    return;
                }
                // If any drops, we need to add in the count of Zs (from __en)
                UINFO(4, " COUNTBITS('z)-> " << nodep);
                AstNodeExpr* const enp = newEnVarRefp(varrefp);
                VNRelinker relinkHandle;
                nodep->unlinkFrBack(&relinkHandle);
                AstNodeExpr* newp = new AstCountOnes{nodep->fileline(), enp};
                if (nonXp) {  // Need to still count '0 or '1 or 'x's
                    if (dropop[0]) {
                        nodep->rhsp()->unlinkFrBack()->deleteTree();
                        nodep->rhsp(nonXp->cloneTreePure(true));
                    }
                    if (dropop[1]) {
                        nodep->thsp()->unlinkFrBack()->deleteTree();
                        nodep->thsp(nonXp->cloneTreePure(true));
                    }
                    if (dropop[2]) {
                        nodep->fhsp()->unlinkFrBack()->deleteTree();
                        nodep->fhsp(nonXp->cloneTreePure(true));
                    }
                    newp = new AstAdd{nodep->fileline(), nodep, newp};
                } else {
                    pushDeletep(nodep);  // TODO: looks dubious that we still iterate this below...
                }
                UINFOTREE(9, newp, "", "countout");
                relinkHandle.relink(newp);
            }
            iterateChildren(nodep);
        }
    }
    void visit(AstPull* nodep) override {
        UINFO(9, dbgState() << nodep);
        AstVarRef* varrefp = nullptr;
        if (VN_IS(nodep->lhsp(), VarRef)) {
            varrefp = VN_AS(nodep->lhsp(), VarRef);
        } else if (VN_IS(nodep->lhsp(), Sel)
                   && VN_IS(VN_AS(nodep->lhsp(), Sel)->fromp(), VarRef)) {
            varrefp = VN_AS(VN_AS(nodep->lhsp(), Sel)->fromp(), VarRef);
        }
        if (!varrefp) {
            UINFOTREE(4, nodep, "", "");
            nodep->v3warn(E_UNSUPPORTED, "Unsupported pullup/down (weak driver) construct.");
        } else {
            if (m_graphing) {
                VL_RESTORER(m_logicp);
                m_logicp = nodep;
                varrefp->access(VAccess::WRITE);
                m_tgraph.setTristate(nodep);
                associateLogic(nodep, varrefp->varp());
            } else {
                // Replace any pullup/pulldowns with assignw logic and set the
                // direction of the pull in the var aux data.  A pull on a
                // constant part select is recorded per bit, so different bits
                // of a bus may be pulled in opposite directions.  Otherwise
                // the pull applies to all bits of the variable.
                varrefp->access(VAccess::WRITE);
                m_tgraph.didProcess(nodep);
                m_tgraph.didProcess(varrefp->varp());
                const AstSel* const selp = VN_CAST(nodep->lhsp(), Sel);
                const AstConst* const lsbp = selp ? VN_CAST(selp->lsbp(), Const) : nullptr;
                if (lsbp) {
                    const int lsb = lsbp->toSInt();
                    for (int i = 0; i < selp->widthConst(); ++i) {
                        setBitPullDirection(varrefp->varp(), lsb + i, nodep->direction());
                    }
                } else {
                    setPullDirection(varrefp->varp(), nodep);
                }
            }
        }
        if (!m_graphing) {
            nodep->unlinkFrBack();
            // Node must persist as var aux data points to it
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
        }
    }

    void iteratePinGuts(AstPin* nodep) {
        if (m_graphing) {
            VL_RESTORER(m_logicp);
            m_logicp = nodep;
            if (nodep->exprp()) {
                associateLogic(nodep->exprp(), nodep);
                associateLogic(nodep, nodep->exprp());
            }
            iterateChildren(nodep);
        } else {
            // All heavy lifting completed in graph visitor.
            if (nodep->exprp()) m_tgraph.didProcess(nodep);
            iterateChildren(nodep);
        }
    }

    // .tri(SEL(trisig,x)) becomes
    //   INPUT:   -> (VARREF(trisig__pinin)),
    //               trisig__pinin = SEL(trisig,x)       // via pinReconnectSimple
    //   OUTPUT:  -> (VARREF(trisig__pinout))
    //               SEL(trisig,x) = trisig__pinout
    //                                  ^-- ->user1p() == trisig__pinen
    //   ENABLE:  -> (VARREF(trisig__pinen)
    // Added complication is the signal may be an output/inout or just
    // input with tie off (or not) up top
    //     PIN  PORT    NEW PORTS AND CONNECTIONS
    //     N/C  input   in(from-resolver), __en(to-resolver-only), __out(to-resolver-only)
    //     N/C  inout   Spec says illegal
    //     N/C  output  Unsupported; Illegal?
    //     wire input   in(from-resolver-with-wire-value), __en(from-resolver-wire),
    //                     __out(to-resolver-only)
    //     wire inout   in, __en, __out
    //     wire output  in, __en, __out
    //     const input  in(from-resolver-with-const-value), __en(from-resolver-const),
    //                     __out(to-resolver-only)
    //     const inout  Spec says illegal
    //     const output Unsupported; Illegal?
    void visit(AstPin* nodep) override {
        if (m_graphing) {
            if (nodep->user2() & U2_GRAPHING) return;  // This pin is already expanded
            nodep->user2Or(U2_GRAPHING);
            // Find child module's new variables.
            AstVar* const enModVarp = static_cast<AstVar*>(nodep->modVarp()->user1p());
            if (!enModVarp) {
                // May have an output only that later connects to a tristate, so simplify now.
                // An output driving a wired net needs an assignment to merge with the other
                // drivers of that net.
                const AstVarRef* const refp = VN_CAST(nodep->exprp(), VarRef);
                const bool wiredOutput = refp && refp->varp()->isWiredNet()
                                         && nodep->modVarp()->direction() == VDirection::OUTPUT;
                V3Inst::pinReconnectSimple(nodep, m_cellp, false, wiredOutput);
                iteratePinGuts(nodep);
                return;  // No __en signals on this pin
            }
            // Tristate exists:
            UINFO(9, dbgState() << nodep);
            UINFOTREE(9, nodep, "", "pin-pre");

            // Empty/in-only; need Z to propagate
            const bool inDeclProcessing = (nodep->exprp()
                                           && nodep->modVarp()->direction() == VDirection::INPUT
                                           // Need to consider the original state
                                           // instead of current state as we converted
                                           // tristates to inputs, which do not want
                                           // to have this.
                                           && !nodep->modVarp()->declDirection().isWritable());
            if (!nodep->exprp()) {  // No-connect; covert to empty connection
                UINFO(5, "Unconnected pin terminate " << nodep);
                AstVar* const ucVarp = getCreateUnconnVarp(nodep, nodep->modVarp()->dtypep());
                nodep->exprp(new AstVarRef{nodep->fileline(), ucVarp,
                                           // We converted, so use declaration output state
                                           nodep->modVarp()->declDirection().isWritable()
                                               ? VAccess::WRITE
                                               : VAccess::READ});
                m_tgraph.setTristate(ucVarp);
                // We don't need a driver on the wire; the lack of one will default to tristate
            } else if (inDeclProcessing) {  // Not an input that was a converted tristate
                // Input only may have driver in underneath module which would stomp
                // the input value.  So make a temporary connection.
                const AstAssignW* const reAssignp
                    = V3Inst::pinReconnectSimple(nodep, m_cellp, true, true);
                UINFO(5, "Input pin buffering: " << reAssignp);
                m_tgraph.setTristate(reAssignp->lhsp());
            }

            // pinReconnectSimple needs to presume input or output behavior; we need both
            // Therefore, create the enable, output and separate input pin,
            // then pinReconnectSimple all
            // Create the output enable pin, connect to new signal
            AstVar* const enVarp = new AstVar{nodep->fileline(), VVarType::MODULETEMP,
                                              nodep->name() + "__en" + std::to_string(m_unique++),
                                              enModVarp->dtypep()};
            if (inDeclProcessing) {  // __en(from-resolver-const) or __en(from-resolver-wire)
                enModVarp->varType2In();
            } else {
                enModVarp->varType2Out();
            }
            UINFO(9, "       newenv " << enVarp);
            AstPin* const enpinp
                = new AstPin{nodep->fileline(), nodep->pinNum(),
                             enModVarp->name(),  // should be {var}"__en"
                             new AstVarRef{nodep->fileline(), enVarp,
                                           inDeclProcessing ? VAccess::READ : VAccess::WRITE}};
            enpinp->modVarp(enModVarp);
            UINFO(9, "       newpin " << enpinp);
            enpinp->user2Or(U2_BOTH);  // don't iterate the pin later
            nodep->addNextHere(enpinp);
            m_modp->addStmtsp(enVarp);
            UINFOTREE(9, enpinp, "", "pin-ena");

            // Create new output pin
            const AstAssignW* outAssignp = nullptr;  // If reconnected, the related assignment
            AstPin* outpinp = nullptr;
            AstVar* const outModVarp = m_varAux(nodep->modVarp()).outVarp;
            if (!outModVarp) {
                // At top, no need for __out as might be input only. Otherwise resolvable.
                if (!m_modp->isTop()) {
                    nodep->v3warn(E_UNSUPPORTED, "Unsupported: tristate in top-level IO: "
                                                     << nodep->prettyNameQ());
                }
            } else {
                AstNodeExpr* const outexprp = VN_AS(nodep->exprp(), NodeExpr)
                                                  ->cloneTreePure(false);  // Note has lvalue() set
                outpinp = new AstPin{nodep->fileline(), nodep->pinNum(),
                                     outModVarp->name(),  // should be {var}"__out"
                                     outexprp};
                outpinp->modVarp(outModVarp);
                UINFO(9, "       newpin " << outpinp);
                outpinp->user2Or(U2_BOTH);  // don't iterate the pin later
                nodep->addNextHere(outpinp);
                // Simplify
                if (inDeclProcessing) {  // Not an input that was a converted tristate
                    // The pin is an input, but we need an output
                    // The if() above is needed because the Visitor is
                    // simple, it will flip ArraySel's and such, but if the
                    // pin is an input the earlier reconnectSimple made it
                    // a VarRef without any ArraySel, etc
                    TristatePinVisitor{outexprp, m_tgraph, true};
                }
                UINFOTREE(9, outpinp, "", "pin-opr");
                outAssignp = V3Inst::pinReconnectSimple(outpinp, m_cellp,
                                                        true);  // Note may change outpinp->exprp()
                UINFOTREE(9, outpinp, "", "pin-out");
                UINFOTREE(9, outAssignp, "", "pin-oas");
                // Must still iterate the outAssignp, as need to build output equation
            }

            // Existing pin becomes an input, and we mark each resulting signal as tristate
            const TristatePinVisitor visitor{nodep->exprp(), m_tgraph, false};
            if (nodep->modVarp()->declDirection().isOutput()) {
                TristateStreamReadVisitor::apply(VN_AS(nodep->exprp(), NodeExpr), m_modp,
                                                 m_unique);
            }
            const AstNode* const inAssignp = V3Inst::pinReconnectSimple(
                nodep, m_cellp, true);  // Note may change nodep->exprp()
            UINFOTREE(9, nodep, "", "pin-in:");
            UINFOTREE(9, inAssignp, "", "pin-as:");

            // Connect enable to output signal
            AstVarRef* exprrefp;  // Tristate variable that the Pin's expression refers to
            if (!outAssignp) {
                if (!outpinp) {
                    exprrefp = nullptr;  // Primary input only
                } else {
                    // pinReconnect should have converted this
                    exprrefp = VN_CAST(outpinp->exprp(), VarRef);
                    if (!exprrefp) {
                        nodep->v3warn(E_UNSUPPORTED, "Unsupported tristate port expression: "
                                                         << nodep->exprp()->prettyTypeNameQ());
                    }
                }
            } else {
                // pinReconnect should have converted this
                exprrefp = VN_CAST(outAssignp->rhsp(),
                                   VarRef);  // This should be the same var as the output pin
                // Tristate stream data, enables, and pulls require matching widths.
                if (VN_IS(outAssignp->lhsp(), NodeStream)
                    && outAssignp->lhsp()->width() != outAssignp->rhsp()->width()) {
                    outAssignp->lhsp()->v3warn(
                        E_UNSUPPORTED,
                        "Unsupported: Tristate streaming port connection with width mismatch.");
                    exprrefp = nullptr;
                } else if (!exprrefp) {
                    nodep->v3warn(E_UNSUPPORTED, "Unsupported tristate port expression: "
                                                     << nodep->exprp()->prettyTypeNameQ());
                }
            }
            if (exprrefp) {
                UINFO(9, "outref " << exprrefp);
                // Mark as now tristated; iteration will pick it up from there
                exprrefp->user1p(new AstVarRef{nodep->fileline(), enVarp, VAccess::READ});
                if (!outAssignp) {
                    mapInsertLhsVarRef(exprrefp);  // insertTristates will convert
                    //                     // to a varref to the __out# variable
                }  // else the assignment deals with the connection

                // Propagate any pullups/pulldowns upwards if necessary
                propagatePulls(exprrefp, m_varAux(nodep->modVarp()));
                if (outAssignp) propagatePulls(outAssignp->lhsp(), m_varAux(nodep->modVarp()));
            }
            // Don't need to visit the created assigns, as it was added at
            // the end of the next links and normal iterateChild recursion
            // will come back to them eventually.
            // Mark the original signal as tristated
            iteratePinGuts(nodep);
        }
        // Not graph building
        else {
            if (nodep->user2() & U2_NONGRAPH) return;  // This pin is already expanded
            nodep->user2Or(U2_NONGRAPH);
            UINFO(9, " " << nodep);
            iteratePinGuts(nodep);
        }
    }

    void handleNodeVarRef(AstNodeVarRef* nodep) {
        UINFO(9, dbgState() << nodep);
        UASSERT_OBJ(nodep->varp(), nodep, "Unlinked");
        if (m_graphing) {
            if (nodep->access().isWriteOrRW()) associateLogic(nodep, nodep->varp());
            if (nodep->access().isReadOrRW()) associateLogic(nodep->varp(), nodep);
            // A plain (non-Z) cross-hierarchy driver has no Z in its own module's graph, so
            // mark a net already known tristate (interface net, or a net whose module already
            // created its __en) tristate here. Interface nets collect the driver as a
            // contribution; a non-interface cross-module tri driver is rejected
            // (E_UNSUPPORTED) later in insertTristates.
            if (nodep->access().isWriteOrRW() && VN_IS(nodep, VarXRef)
                && (m_varAux(nodep->varp()).ifaceTristate || nodep->varp()->user1p())) {
                m_tgraph.setTristate(nodep->varp());
            }
        } else {
            if (nodep->user2() & U2_NONGRAPH) return;  // Processed
            nodep->user2Or(U2_NONGRAPH);
            // Detect all var lhs drivers and adds them to the
            // VarMap so that after the walk through the module we can expand
            // any tristate logic on the driver.
            if (nodep->access().isWriteOrRW() && m_tgraph.isTristate(nodep->varp())) {
                UINFO(9, "     Ref-to-lvalue " << nodep);
                if (m_inAlias) {
                    nodep->v3warn(E_UNSUPPORTED,
                                  "Unsupported: Tristate variable referenced in alias: "
                                      << nodep->prettyNameQ());
                    return;
                }
                UASSERT_OBJ(!nodep->access().isRW(), nodep, "Tristate unexpected on R/W access");
                m_tgraph.didProcess(nodep);
                mapInsertLhsVarRef(nodep);
            } else if (nodep->access().isReadOnly()
                       // Not already processed, nor varref from visit(AstPin) creation
                       && !nodep->user1p()
                       // Reference to another tristate variable
                       && m_tgraph.isTristate(nodep->varp())
                       // and in a position where it feeds upstream to another tristate
                       && m_tgraph.feedsTri(nodep)) {
                // Then propagate the enable from the original variable
                m_tgraph.didProcess(nodep);
                UINFO(9, "     Ref-to-tri " << nodep);
                FileLine* const fl = nodep->fileline();
                AstVar* const enVarp = getCreateEnVarp(nodep->varp(), false);
                if (AstVarXRef* const xrefp = VN_CAST(nodep, VarXRef)) {
                    nodep->user1p(newVarXRef(fl, enVarp, xrefp->dotted(), VAccess::READ,
                                             xrefp->inlinedDots()));
                } else {
                    nodep->user1p(new AstVarRef{fl, enVarp, VAccess::READ});
                }
            }
        }
    }

    void visit(AstVarRef* nodep) override { handleNodeVarRef(nodep); }
    void visit(AstVarXRef* nodep) override { handleNodeVarRef(nodep); }

    void visit(AstVar* nodep) override {
        iterateChildren(nodep);
        UINFO(9, dbgState() << nodep);
        if (m_graphing) {
            // If tri0/1 force a pullup
            if (nodep->user2() & U2_GRAPHING) return;  // Already processed
            nodep->user2Or(U2_GRAPHING);

            if ((nodep->isPulldown() || nodep->isPullup()) && !m_aliasMap.count(nodep)) {
                AstNode* const newp = new AstPull{
                    nodep->fileline(), new AstVarRef{nodep->fileline(), nodep, VAccess::WRITE},
                    nodep->isPullup()};
                UINFO(9, "       newpul " << newp);
                nodep->addNextHere(newp);
                // We'll iterate on the new AstPull later
            }
            if (nodep->isInout()) {
                //|| varp->isOutput()
                // Note unconnected output only changes behavior vs. previous
                // versions and causes outputs that don't come from anywhere to
                // possibly create connection errors.
                // One example of problems is this:  "output z;  task t; z <= {something}; endtask"
                UINFO(9, "  setTristate-inout " << nodep);
                m_tgraph.setTristate(nodep);
            }
        } else {  // !graphing
            if (m_tgraph.isTristate(nodep)) {
                // nodep->isPulldown() || nodep->isPullup() handled in TristateGraphVisitor
                m_tgraph.didProcess(nodep);
            }
        }
    }

    void visit(AstNodeModule* nodep) override {
        // Interfaces are processed first in the constructor; skip the duplicate visit
        // during the later iterateChildrenBackwardsConst() pass over all modules.
        if (m_processedIfaces && VN_IS(nodep, Iface)) return;
        UINFO(8, dbgState() << nodep);
        VL_RESTORER(m_modp);
        VL_RESTORER(m_graphing);
        VL_RESTORER(m_unique);
        VL_RESTORER_CLEAR(m_lhsmap);
        VL_RESTORER_CLEAR(m_assigns);
        VL_RESTORER_CLEAR(m_assignEnps);
        VL_RESTORER_CLEAR(m_proceduralEnables);
        VL_RESTORER_CLEAR(m_aliasEntries);
        VL_RESTORER_CLEAR(m_aliasMap);
        VL_RESTORER_CLEAR(m_aliasTriLhs);
        // Not preserved, needs pointer instead: TristateGraph origTgraph = m_tgraph;
        UASSERT_OBJ(m_tgraph.empty(), nodep, "Unsupported: NodeModule under NodeModule");

        // Clear state
        m_graphing = false;
        m_tgraph.clearAndCheck();
        m_unique = 0;
        m_logicp = nullptr;
        m_modp = nodep;
        prepareAliases(nodep);
        // Walk the graph, finding all variables and tristate constructs
        m_graphing = true;
        UINFO(9, dbgState() << "graphing mod " << nodep);
        iterateChildren(nodep);
        m_graphing = false;
        UINFO(9, dbgState() << "processing mod " << nodep);

        // Merge the assignments for very Wired net LHS : wor, trior, wand and triand
        mergeWiredNetsAssignments();
        // Remove all assignments not stronger than the strongest uniform constant
        removeAssignmentsNotStrongerThanUniformConstant();
        // Use graph to find tristate signals
        m_tgraph.graphWalk(nodep);

        // Remove all assignments not stronger than the strongest non-tristate RHS
        removeAssignmentsNotStrongerThanNonTristate();

        // Build the LHS drivers map for this module
        iterateChildren(nodep);
        // Insert new logic for all tristates
        insertTristates(nodep);
        insertProceduralEnableAssignments(nodep);
        emitAliasShadows(nodep);

        for (auto& assignEnp : m_assignEnps) {
            VL_DO_DANGLING(assignEnp.second->deleteTree(), assignEnp.second);
        }
        m_assignEnps.clear();

        m_tgraph.clearAndCheck();  // Recursion not supported
    }

    void visit(AstClass* nodep) override {
        // don't deal with classes
    }
    void visit(AstNodeFTask* nodep) override {
        // don't deal with functions
    }

    void visit(AstCaseItem* nodep) override {
        // don't deal with casez compare '???? values
        iterateAndNextNull(nodep->stmtsp());
    }

    void visit(AstCell* nodep) override {
        VL_RESTORER(m_cellp);
        VL_RESTORER(m_alhs);
        m_cellp = nodep;
        m_alhs = false;
        iterateChildren(nodep);
    }

    // Default: Just iterate
    void visit(AstNode* nodep) override {
        iterateChildren(nodep);
        checkUnhandled(nodep);
    }

    void combineIfaceContribs() {
        // After all modules have been processed, combine per-module contributions
        // for each interface tristate signal into final resolution logic.
        // Key is the canonical AstVar in the interface module (shared across instances).
        for (const std::pair<AstVar* const, std::vector<std::pair<AstVar*, AstVar*>>>& kv :
             m_ifaceContribs) {
            AstVar* const invarp = kv.first;
            const std::vector<std::pair<AstVar*, AstVar*>>& contribs = kv.second;
            AstNodeModule* const ifaceModp = varOwnerp(invarp);
            UASSERT_OBJ(ifaceModp, invarp, "Interface tristate var has no parent module");
            FileLine* const fl = invarp->fileline();

            UINFO(8, "  IFACE COMBINE " << contribs.size() << " contribs for " << invarp);

            // Build resolution: d = (out0 & en0) | (out1 & en1) | ... | (~combined_en & pull)
            AstNodeExpr* orp = nullptr;
            AstNodeExpr* enp = nullptr;

            for (const std::pair<AstVar*, AstVar*>& contrib : contribs) {
                AstVar* const contribEnp = contrib.first;
                AstVar* const contribOutp = contrib.second;

                AstNodeExpr* const outRefp = new AstVarRef{fl, contribOutp, VAccess::READ};
                AstNodeExpr* const enRefp = new AstVarRef{fl, contribEnp, VAccess::READ};
                AstNodeExpr* const andp = new AstAnd{fl, outRefp, enRefp};

                orp = (!orp) ? andp : new AstOr{fl, orp, andp};

                AstNodeExpr* const enRef2p = new AstVarRef{fl, contribEnp, VAccess::READ};
                enp = (!enp) ? enRef2p : new AstOr{fl, enp, enRef2p};
            }

            // Create or get __en var for this interface signal
            AstVar* envarp = VN_CAST(invarp->user1p(), Var);
            if (!envarp) {
                envarp = new AstVar{fl, VVarType::MODULETEMP, invarp->name() + "__en", invarp};
                envarp->setDfgTriLowered();
                ifaceModp->addStmtsp(envarp);
                invarp->user1p(envarp);
            }

            // Assign combined enable
            AstAssignW* const enAssp
                = new AstAssignW{fl, new AstVarRef{fl, envarp, VAccess::WRITE}, enp};
            UINFOTREE(9, enAssp, "", "iface-enAssp");
            ifaceModp->addStmtsp(new AstAlways{enAssp});

            // Pull resolution
            const AstPull* const pullp = m_varAux(invarp).pullp;
            const bool pull1 = pullp && pullp->direction() == 1;  // Else default is down

            AstNodeExpr* undrivenp = new AstNot{fl, new AstVarRef{fl, envarp, VAccess::READ}};
            undrivenp = new AstAnd{fl, undrivenp, newAllZerosOrOnes(invarp, pull1)};
            orp = new AstOr{fl, orp, undrivenp};

            // Assign final value to invarp
            AstAssignW* const assp
                = new AstAssignW{fl, new AstVarRef{fl, invarp, VAccess::WRITE}, orp};
            assp->user2Or(U2_BOTH);
            UINFOTREE(9, assp, "", "iface-lhsp-eqn");
            ifaceModp->addStmtsp(new AstAlways{assp});
        }
    }

public:
    // CONSTRUCTORS
    explicit TristateVisitor(AstNetlist* netlistp) {
        m_tgraph.clearAndCheck();
        TristateOwnerVisitor{netlistp, m_varOwnerps};
        // Process interface modules first, so an interface tristate net is recorded
        // (AuxAstVar::ifaceTristate) before any module that drives it across hierarchy is
        // graphed. A module driving such a net with a plain (non-Z) assign has no Z in its
        // own graph to mark the net tristate, so without this its driver would be dropped.
        // Collect only the interfaces (reverse declaration order to match the pass below).
        std::vector<AstNodeModule*> ifacesp;
        for (AstNode* const modp : netlistp->modulespList()) {
            if (VN_IS(modp, Iface)) ifacesp.push_back(VN_AS(modp, NodeModule));
        }
        for (auto it = ifacesp.rbegin(); it != ifacesp.rend(); ++it) iterate(*it);
        m_processedIfaces = true;
        // Then the rest in the historical order; interfaces are skipped (already done).
        iterateChildrenBackwardsConst(netlistp);
        if (!m_allAliasedVars.empty()) TristateAliasXRefCheckVisitor{m_allAliasedVars, netlistp};

        // Combine interface tristate contributions after all modules processed
        combineIfaceContribs();

#ifdef VL_LEAK_CHECKS
        // It's a bit chaotic up there
        std::vector<AstNode*> unusedRootps;
        netlistp->foreach([&](AstNode* nodep) {
            AstNode* const enp = nodep->user1p();
            if (!enp) return;
            if (enp->backp()) return;
            unusedRootps.emplace_back(enp);
        });
        for (AstNode* const nodep : unusedRootps) VL_DO_DANGLING(nodep->deleteTree(), nodep);
#endif
    }
    ~TristateVisitor() override {
        V3Stats::addStat("Tristate, Tristate resolved nets", m_statTriSigs);
    }
};

//######################################################################
// Tristate class functions

void V3Tristate::tristateAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    { TristateVisitor{nodep}; }  // Destruct before checking
    V3Global::dumpCheckGlobalTree("tristate", 0, dumpTreeEitherLevel() >= 3);
}
