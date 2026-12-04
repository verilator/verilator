// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Activity-driven evaluation of ordered logic
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// The ordered ACT functions are partitioned into supernodes: groups of up to
// --opt-activity-group assignments that are independent of each other's
// intermediate values. Each supernode has one activity bit. A supernode is a
// seed when its inputs cannot be proven to come from an earlier known
// producer, when it reads an externally writable signal, or when it contains
// control flow; seed supernodes run on every ACT entry. A non-seed
// register-gated supernode is enabled by a change bit recorded from the NBA
// region. A producer supernode compares the tracked outputs read by its
// successor supernodes against shadow values and sets the successor activity
// bits when a value changed. Activity bits are cleared when their supernode
// runs.
//
// Clocked functions in the NBA region may instead be split into connected
// components of statements and gated by comparing the values each component
// reads against shadows. A component with side effects, or whose cost exceeds
// the saved work, stays a seed. The whole component is kept together so a
// skipped part cannot leave a temporary at a seed statement's value.
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2026-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Activity.h"

#include "V3Stats.h"

#include <algorithm>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

namespace {

using VscpSet = std::unordered_set<AstVarScope*>;
using VscpMap = std::unordered_map<AstVarScope*, AstVarScope*>;
using CfuncSet = std::unordered_set<const AstCFunc*>;

static constexpr uint32_t ACTIVITY_WORD_BITS = 32;
static constexpr size_t MAX_WRITERS_PER_INPUT = 8;

enum class Region : uint8_t { ACT, NBA };

bool varScopeLess(const AstVarScope* ap, const AstVarScope* bp) { return ap->name() < bp->name(); }

bool isTrackedVar(const AstVarScope* vscp) {
    const AstBasicDType* const dtypep = VN_CAST(vscp->dtypep()->skipRefp(), BasicDType);
    return dtypep && dtypep->isIntegralOrPacked() && !dtypep->isFourstate() && dtypep->width() > 0;
}

bool isExternallyVisible(const AstVarScope* vscp) {
    const AstVar* const varp = vscp->varp();
    return varp->isSigPublic() || varp->isSigModPublic() || varp->isSigUserRdPublic()
           || varp->isSigUserRWPublic() || varp->isIO()
           || (v3Global.opt.trace() && vscp->isTrace());
}

bool isExternallyWritable(const AstVarScope* vscp) {
    const AstVar* const varp = vscp->varp();
    return varp->isSigPublic() || varp->isSigModPublic() || varp->isSigUserRWPublic()
           || varp->isInout() || varp->isWrittenByDpi();
}

//######################################################################
// Activity access visitor
//
// Records the reads, writes, and assignment count of one ordered statement.

class ActivityAccessVisitor final : public VNVisitorConst {
    VscpSet& m_reads;  // Reads found
    VscpSet& m_writes;  // Writes found
    uint32_t& m_assigns;  // Assignments found

    void visit(AstVarRef* nodep) override {
        if (nodep->access().isReadOrRW()) m_reads.emplace(nodep->varScopep());
        if (nodep->access().isWriteOrRW()) m_writes.emplace(nodep->varScopep());
    }
    void visit(AstAssign* nodep) override {
        ++m_assigns;
        iterateChildrenConst(nodep);
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    ActivityAccessVisitor(AstNode* nodep, VscpSet& reads, VscpSet& writes, uint32_t& assigns)
        : m_reads{reads}
        , m_writes{writes}
        , m_assigns{assigns} {
        iterateConst(nodep);
    }
};

//######################################################################
// Activity instruction visitor
//
// Estimates the work performed by one ordered statement.

class ActivityInstrVisitor final : public VNVisitorConst {
    uint64_t m_instrs = 0;  // Rough instruction count

    void visit(AstNode* nodep) override {
        m_instrs += static_cast<uint64_t>(std::max(1, nodep->instrCount()));
        iterateChildrenConst(nodep);
    }

public:
    explicit ActivityInstrVisitor(AstNode* nodep) { iterateConst(nodep); }
    uint64_t instrs() const { return m_instrs; }
};

//######################################################################
// Activity gatable visitor
//
// Tests whether every node in a function body is pure and can be guarded.

class ActivityGatableVisitor final : public VNVisitorConst {
    bool m_gatable = true;  // True while all visited nodes are pure

    void visit(AstNode* nodep) override {
        if (!m_gatable) return;
        if (!nodep->isPure()) {
            m_gatable = false;
            return;
        }
        iterateChildrenConst(nodep);
    }

public:
    explicit ActivityGatableVisitor(AstNode* nodep) { iterateConst(nodep); }
    bool gatable() const { return m_gatable; }
};

//######################################################################
// Activity barrier visitor
//
// Tests whether a statement contains control flow, which must form its own
// always-active supernode.

class ActivityBlockCallVisitor final : public VNVisitorConst {
    const CfuncSet& m_blockFuncs;  // Hoisted activity-block functions
    bool m_ok = true;  // True while all calls are to activity blocks

    void visit(AstComment*) override {}
    void visit(AstIf* nodep) override {
        if (m_ok) iterateChildrenConst(nodep);
    }
    void visit(AstBegin* nodep) override {
        if (m_ok) iterateChildrenConst(nodep);
    }
    void visit(AstStmtExpr* nodep) override {
        if (!VN_IS(nodep->exprp(), CCall)) {
            m_ok = false;
            return;
        }
        iterateChildrenConst(nodep);
    }
    void visit(AstCCall* nodep) override {
        if (!m_blockFuncs.count(nodep->funcp())) {
            m_ok = false;
            return;
        }
        iterateChildrenConst(nodep);
    }
    void visit(AstNodeStmt*) override { m_ok = false; }
    void visit(AstNode* nodep) override {
        if (m_ok) iterateChildrenConst(nodep);
    }

public:
    ActivityBlockCallVisitor(AstNode* nodep, const CfuncSet& blockFuncs)
        : m_blockFuncs{blockFuncs} {
        iterateAndNextConstNull(nodep);
    }
    bool ok() const { return m_ok; }
};

class ActivityBarrierVisitor final : public VNVisitorConst {
    bool m_barrier = false;  // True when control flow was found

    // Case, repeat, foreach, fork and disable have been lowered before scheduling,
    // so only if and loop statements remain as control flow here.
    void visit(AstIf* nodep) override { m_barrier = true; }
    void visit(AstLoop* nodep) override { m_barrier = true; }
    void visit(AstNode* nodep) override {
        if (!m_barrier) iterateChildrenConst(nodep);
    }

public:
    explicit ActivityBarrierVisitor(AstNode* nodep) { iterateConst(nodep); }
    bool barrier() const { return m_barrier; }
};

//######################################################################
// Activity impure visitor
//
// Tests whether a statement has side effects that must not be skipped.

class ActivityImpureVisitor final : public VNVisitorConst {
    bool m_impure = false;  // True when a side-effecting node was found

    void visit(AstNodeCCall* nodep) override { m_impure = true; }
    void visit(AstCMethodHard* nodep) override { m_impure = true; }
    void visit(AstCStmt* nodep) override { m_impure = true; }
    void visit(AstCExpr* nodep) override { m_impure = true; }
    void visit(AstTime* nodep) override { m_impure = true; }
    void visit(AstTimeD* nodep) override { m_impure = true; }
    void visit(AstTimeImport* nodep) override { m_impure = true; }
    void visit(AstRand* nodep) override { m_impure = true; }
    void visit(AstRandRNG* nodep) override { m_impure = true; }
    void visit(AstURandomRange* nodep) override { m_impure = true; }
    void visit(AstNodeCoverOrAssert* nodep) override { m_impure = true; }
    void visit(AstNode* nodep) override {
        if (!m_impure && !nodep->isPure()) m_impure = true;
        if (!m_impure) iterateChildrenConst(nodep);
    }

public:
    explicit ActivityImpureVisitor(AstNode* nodep) { iterateConst(nodep); }
    bool impure() const { return m_impure; }
};

//######################################################################
// Activity call visitor
//
// Collects the functions called from a function body.

class ActivityCallVisitor final : public VNVisitorConst {
    std::vector<AstCFunc*>& m_funcps;  // Called functions

    void visit(AstCCall* nodep) override {
        m_funcps.emplace_back(nodep->funcp());
        iterateChildrenConst(nodep);
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    ActivityCallVisitor(AstNode* nodep, std::vector<AstCFunc*>& funcps)
        : m_funcps{funcps} {
        iterateAndNextConstNull(nodep);
    }
};

//######################################################################
// Activity call counter visitor
//
// Counts how often each function is called from a function body.

class ActivityCallCounterVisitor final : public VNVisitorConst {
    std::unordered_map<const AstCFunc*, uint32_t>& m_counts;

    void visit(AstCCall* nodep) override {
        ++m_counts[nodep->funcp()];
        iterateChildrenConst(nodep);
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    ActivityCallCounterVisitor(AstNode* nodep,
                               std::unordered_map<const AstCFunc*, uint32_t>& counts)
        : m_counts{counts} {
        iterateConst(nodep);
    }
};

//######################################################################
// Activity writer visitor
//
// Records the functions that write each variable.

class ActivityWriterVisitor final : public VNVisitorConst {
    std::unordered_map<const AstVarScope*, CfuncSet>& m_writers;
    const AstCFunc* m_cfuncp = nullptr;  // Function being scanned

    void visit(AstCFunc* nodep) override {
        VL_RESTORER(m_cfuncp);
        m_cfuncp = nodep;
        iterateChildrenConst(nodep);
    }
    void visit(AstVarRef* nodep) override {
        if (m_cfuncp && nodep->access().isWriteOrRW()) {
            m_writers[nodep->varScopep()].emplace(m_cfuncp);
        }
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    ActivityWriterVisitor(AstNode* nodep,
                          std::unordered_map<const AstVarScope*, CfuncSet>& writers)
        : m_writers{writers} {
        iterateConst(nodep);
    }
};

struct GateEdge final {
    uint32_t m_reg = 0;  // Register generation index
    uint32_t m_seen = 0;  // Seen generation index
};

struct Group final {
    Region m_region = Region::ACT;  // Region this supernode belongs to
    AstCFunc* m_funcp = nullptr;  // Function containing the supernode
    std::vector<AstNodeStmt*> m_stmtps;  // Statements in the supernode
    std::vector<VscpSet> m_stmtReads;  // Reads of each statement
    std::vector<std::vector<AstVarScope*>> m_stmtWrites;  // Writes of each statement
    VscpSet m_writes;  // All variables written by the supernode
    VscpSet m_trackedWrites;  // Writes that can be compared
    VscpSet m_trackedOutputs;  // Writes read by a successor
    VscpSet m_inputs;  // Values read before written in the supernode
    VscpSet m_regInputs;  // Inputs written by NBA registers
    std::vector<uint32_t> m_succs;  // Successor supernodes
    std::map<uint32_t, uint32_t> m_succMasks;  // Successor masks by word
    std::map<uint32_t, uint32_t> m_regMasks;  // Register masks by word
    std::vector<GateEdge> m_gateEdges;  // Compact generation edges
    uint32_t m_assigns = 0;  // Assignment count
    uint64_t m_instrs = 0;  // Rough instruction count
    uint32_t m_word = 0;  // Activity word index
    uint32_t m_bit = 0;  // Activity bit index
    bool m_seed = false;  // True when always active
    bool m_inputGated = false;  // True when gated by comparing its inputs
    bool m_hasProducer = false;  // True when a predecessor can activate this group
    AstVarScope* m_disabledp = nullptr;  // True when input gating was disabled
    AstVarScope* m_runp = nullptr;  // Consecutive gated runs
    AstVarScope* m_epochp = nullptr;  // Calls since gating was disabled
    bool m_barrier = false;  // True when the supernode has control flow
    bool m_trackChanges = false;  // True when outputs may activate successors
    bool m_runPropagate = false;  // True when the group propagates changes
    bool m_activityBlock = false;  // True when the group is a hoisted clocked block
};

struct CfuncPlan final {
    AstCFunc* m_funcp = nullptr;  // Function being instrumented
    Region m_region = Region::ACT;  // Region this plan belongs to
    std::vector<size_t> m_groupIndices;  // Indices of its supernodes
    AstVarScope* m_initVscp = nullptr;  // First-call flag
    AstVarScope* m_chgVscp = nullptr;  // Change flag used by the function
    bool m_inputGated = false;  // True when groups compare their own inputs
};

class ActivityInstrumenter final {
    AstNetlist* const m_netlistp;  // Netlist being instrumented
    AstVarScope* m_bitsVscp = nullptr;  // Supernode activity bits
    AstVarScope* m_regBitsVscp = nullptr;  // Register change bits
    AstVarScope* m_regGenVscp = nullptr;  // Compact register generations
    AstVarScope* m_seenVscp = nullptr;  // Compact consumed generations
    AstVarScope* m_initedVscp = nullptr;  // Compact first-call flag
    VscpMap m_shadowVscps;  // Shadow value of each tracked variable
    VscpMap m_regShadowVscps;  // Shadow value of each register
    std::unordered_map<AstVarScope*, uint32_t> m_regBits;  // Register bit index
    std::unordered_map<AstVarScope*, uint32_t> m_compactRegBits;  // Compact register index
    std::unordered_map<const AstCFunc*, std::unordered_map<AstVarScope*, uint32_t>>
        m_funcRegBits;  // Compact bits by function
    std::unordered_map<const AstCFunc*, const AstCFunc*> m_funcOwners;  // MTask owner by function
    std::unordered_map<const AstCFunc*, std::vector<size_t>> m_mtaskGroups;  // Groups by MTask
    std::vector<Group> m_groups;  // All supernodes
    std::vector<CfuncPlan> m_plans;  // Instrumented functions
    CfuncSet m_actFuncs;  // Functions evaluated in the ACT region
    CfuncSet m_nbaFuncs;  // Functions evaluated in the NBA region
    CfuncSet m_blockFuncs;  // Hoisted activity-block functions
    CfuncSet m_onceFuncs;  // Functions evaluated once
    const bool m_atomic = v3Global.opt.mtasks();  // True when bitmaps use atomics
    bool m_compactNba = false;  // True when using compact NBA gating
    uint32_t m_compactRegs = 0;  // Number of compact register generations
    uint32_t m_compactSeens = 0;  // Number of compact seen slots
    std::unordered_map<const AstVarScope*, CfuncSet> m_varWriters;  // Writers by variable
    uint32_t m_shadowNum = 0;  // Next shadow variable number
    uint32_t m_regShadowNum = 0;  // Next register shadow number
    uint32_t m_initNum = 0;  // Next first-call flag number
    uint32_t m_compactNum = 0;  // Next compact temporary number
    size_t m_inputPlanGroups = 0;  // Groups belonging to input-gated plans
    size_t m_inputPlans = 0;  // Input-gated NBA functions
    size_t m_activeMtasks = 0;  // MTasks with activity predicates
    size_t m_nonCompactMtasks = 0;  // Non-compact MTasks with predicates

    AstVarScope* newTopTemp(const std::string& name, AstNodeDType* dtypep) {
        AstVarScope* const vscp = m_netlistp->topScopep()->createTemp(name, dtypep);
        vscp->varp()->noReset(true);
        vscp->varp()->isInternal(true);
        vscp->varp()->trace(false);
        return vscp;
    }
    AstVarScope* newTopTemp(const std::string& name, unsigned width) {
        return newTopTemp(name, m_netlistp->findBitDType(width, width, VSigning::UNSIGNED));
    }
    AstVarScope* newInitTemp(const std::string& name) {
        AstVarScope* const vscp = m_netlistp->topScopep()->createTemp(name, 1);
        vscp->varp()->isInternal(true);
        vscp->varp()->trace(false);
        return vscp;
    }

    AstVarScope* newBitArray(const std::string& name, uint32_t bits, bool atomic) {
        FileLine* const flp = m_netlistp->fileline();
        const uint32_t words
            = atomic ? bits : (bits + ACTIVITY_WORD_BITS - 1) / ACTIVITY_WORD_BITS;
        AstNodeDType* wordDTypep = nullptr;
        if (atomic) {
            wordDTypep = new AstCDType{flp, "std::atomic<uint32_t>"};
            m_netlistp->typeTablep()->addTypesp(wordDTypep);
        } else {
            wordDTypep = m_netlistp->findBitDType(ACTIVITY_WORD_BITS, ACTIVITY_WORD_BITS,
                                                  VSigning::UNSIGNED);
        }
        AstRange* const rangep = new AstRange{flp, static_cast<int>(words) - 1, 0};
        AstUnpackArrayDType* const dtypep = new AstUnpackArrayDType{flp, wordDTypep, rangep};
        m_netlistp->typeTablep()->addTypesp(dtypep);
        return newTopTemp(name, dtypep);
    }

    static AstNodeExpr* newWordRef(FileLine* flp, AstVarScope* arrayVscp, uint32_t word,
                                   VAccess access) {
        return new AstArraySel{
            flp, new AstVarRef{flp, arrayVscp, access},
            new AstConst{flp, AstConst::WidthedValue{}, ACTIVITY_WORD_BITS, word}};
    }

    AstNodeStmt* newOrWord(FileLine* flp, AstVarScope* arrayVscp, uint32_t word, uint32_t mask) {
        if (m_atomic) {
            AstCMethodHard* const callp = new AstCMethodHard{
                flp, newWordRef(flp, arrayVscp, word, VAccess::READWRITE),
                VCMethod::ATOMIC_FETCH_OR,
                new AstConst{flp, AstConst::WidthedValue{}, ACTIVITY_WORD_BITS, mask}};
            callp->dtypeSetUInt32();
            return callp->makeStmt();
        }
        return new AstAssign{
            flp, newWordRef(flp, arrayVscp, word, VAccess::WRITE),
            new AstOr{flp, newWordRef(flp, arrayVscp, word, VAccess::READ),
                      new AstConst{flp, AstConst::WidthedValue{}, ACTIVITY_WORD_BITS, mask}}};
    }

    static AstNodeExpr* newChangedTerm(FileLine* flp, AstVarScope* regGenVscp,
                                       AstVarScope* seenVscp, uint32_t regIndex,
                                       uint32_t seenIndex) {
        return new AstNeq{flp, newWordRef(flp, regGenVscp, regIndex, VAccess::READ),
                          newWordRef(flp, seenVscp, seenIndex, VAccess::READ)};
    }

    AstNodeExpr* newGroupGate(FileLine* flp, uint32_t groupIndex) const {
        AstNodeExpr* condp = nullptr;
        for (const GateEdge& edge : m_groups[groupIndex].m_gateEdges) {
            AstNodeExpr* const termp
                = newChangedTerm(flp, m_regGenVscp, m_seenVscp, edge.m_reg, edge.m_seen);
            condp = condp ? static_cast<AstNodeExpr*>(new AstOr{flp, condp, termp}) : termp;
        }
        return condp;
    }

    AstNodeStmt* newClearBit(FileLine* flp, AstVarScope* arrayVscp, uint32_t word, uint32_t mask) {
        if (m_atomic) {
            AstCMethodHard* const callp = new AstCMethodHard{
                flp, newWordRef(flp, arrayVscp, word, VAccess::WRITE), VCMethod::ATOMIC_STORE,
                new AstConst{flp, AstConst::WidthedValue{}, ACTIVITY_WORD_BITS, 0U}};
            callp->dtypeSetVoid();
            return callp->makeStmt();
        }
        return new AstAssign{
            flp, newWordRef(flp, arrayVscp, word, VAccess::WRITE),
            new AstAnd{flp, newWordRef(flp, arrayVscp, word, VAccess::READ),
                       new AstConst{flp, AstConst::WidthedValue{}, ACTIVITY_WORD_BITS, ~mask}}};
    }

    static AstNodeStmt* newFill(FileLine* flp, AstVarScope* arrayVscp, uint32_t value) {
        AstCMethodHard* const callp = new AstCMethodHard{
            flp, new AstVarRef{flp, arrayVscp, VAccess::WRITE}, VCMethod::UNPACKED_FILL,
            new AstConst{flp, AstConst::WidthedValue{}, ACTIVITY_WORD_BITS, value}};
        callp->dtypeSetVoid();
        return callp->makeStmt();
    }

    static void prependStmt(AstCFunc* funcp, AstNodeStmt* stmtp) {
        if (!stmtp) return;
        AstNodeStmt* const bodyp = funcp->stmtsp();
        if (bodyp) bodyp->unlinkFrBackWithNext();
        funcp->addStmtsp(AstNode::addNext(stmtp, bodyp));
    }

    static VscpSet computeInputs(const Group& group) {
        VscpSet produced;
        VscpSet inputs;
        for (size_t s = 0; s < group.m_stmtps.size(); ++s) {
            for (AstVarScope* const vscp : group.m_stmtReads[s]) {
                if (!produced.count(vscp)) inputs.emplace(vscp);
            }
            produced.insert(group.m_stmtWrites[s].begin(), group.m_stmtWrites[s].end());
        }
        return inputs;
    }

    void buildPlanGroups(CfuncPlan& plan) {
        struct Atom final {
            AstNodeStmt* m_stmtp = nullptr;  // Statement of the atom
            VscpSet m_reads;  // Variables read by the atom
            std::vector<AstVarScope*> m_writes;  // Variables written by the atom
            uint32_t m_assigns = 0;  // Assignment count
            uint64_t m_instrs = 0;  // Rough instruction count
            bool m_barrier = false;  // True when the atom has control flow
            bool m_impure = false;  // True when the atom has side effects
        };

        std::vector<Atom> atoms;
        for (AstNodeStmt* stmtp = plan.m_funcp->stmtsp(); stmtp;
             stmtp = VN_AS(stmtp->nextp(), NodeStmt)) {
            Atom atom;
            atom.m_stmtp = stmtp;
            VscpSet writeSet;
            ActivityAccessVisitor{stmtp, atom.m_reads, writeSet, atom.m_assigns};
            atom.m_writes.assign(writeSet.begin(), writeSet.end());
            std::sort(atom.m_writes.begin(), atom.m_writes.end(), varScopeLess);
            atom.m_barrier = ActivityBarrierVisitor{stmtp}.barrier();
            atom.m_impure = ActivityImpureVisitor{stmtp}.impure();
            atom.m_instrs = ActivityInstrVisitor{stmtp}.instrs();
            atoms.emplace_back(std::move(atom));
        }

        const size_t groupSize = static_cast<size_t>(std::max(1, v3Global.opt.optActivityGroup()));
        const size_t nAtoms = atoms.size();
        std::vector<size_t> parent(nAtoms);
        for (size_t i = 0; i < nAtoms; ++i) parent[i] = i;
        const auto findRoot = [&parent](size_t index) {
            while (parent[index] != index) {
                parent[index] = parent[parent[index]];
                index = parent[index];
            }
            return index;
        };
        const auto unite = [&findRoot, &parent](size_t ap, size_t bp) {
            const size_t aRoot = findRoot(ap);
            const size_t bRoot = findRoot(bp);
            if (aRoot != bRoot) parent[bRoot] = aRoot;
        };

        std::unordered_map<AstVarScope*, std::vector<size_t>> writers;
        std::unordered_map<AstVarScope*, std::vector<size_t>> readers;
        for (size_t i = 0; i < nAtoms; ++i) {
            for (AstVarScope* const vscp : atoms[i].m_writes) writers[vscp].emplace_back(i);
            for (AstVarScope* const vscp : atoms[i].m_reads) readers[vscp].emplace_back(i);
        }
        for (const auto& pair : writers) {
            const std::vector<size_t>& writerIndices = pair.second;
            if (writerIndices.empty()) continue;
            for (size_t i = 1; i < writerIndices.size(); ++i) {
                unite(writerIndices[0], writerIndices[i]);
            }
            const auto readIt = readers.find(pair.first);
            if (readIt == readers.end()) continue;
            for (const size_t reader : readIt->second) unite(writerIndices[0], reader);
        }

        std::map<size_t, std::vector<size_t>> components;
        for (size_t i = 0; i < nAtoms; ++i) components[findRoot(i)].emplace_back(i);

        struct Built final {
            size_t m_minAtom = 0;  // First atom index
            Group m_group;  // Supernode built from the component
        };
        std::vector<Built> built;
        const auto emitGroup = [&](const std::vector<size_t>& chunk) {
            Built item;
            item.m_minAtom = chunk.front();
            Group& group = item.m_group;
            group.m_region = plan.m_region;
            group.m_funcp = plan.m_funcp;
            group.m_inputGated = plan.m_inputGated;
            for (const size_t atomIndex : chunk) {
                const Atom& atom = atoms[atomIndex];
                if (plan.m_inputGated && atom.m_impure) group.m_seed = true;
                group.m_writes.insert(atom.m_writes.begin(), atom.m_writes.end());
                group.m_stmtReads.emplace_back(atom.m_reads);
                group.m_stmtWrites.emplace_back(atom.m_writes);
                group.m_stmtps.emplace_back(atom.m_stmtp);
                group.m_assigns += atom.m_assigns;
                group.m_instrs += atom.m_instrs;
            }
            for (AstVarScope* const vscp : group.m_writes) {
                if (isTrackedVar(vscp)) group.m_trackedWrites.emplace(vscp);
            }
            built.emplace_back(std::move(item));
        };

        for (const auto& pair : components) {
            const std::vector<size_t>& component = pair.second;
            if (plan.m_inputGated) {
                // Keep the whole connected component together. A seed statement
                // and a gated statement sharing a temporary would otherwise be
                // split, and skipping the gated part could leave the temporary
                // at the seed statement's value.
                bool impure = false;
                for (const size_t atomIndex : component) {
                    if (atoms[atomIndex].m_impure) impure = true;
                }
                emitGroup(component);
                built.back().m_group.m_seed = impure;
                continue;
            }
            std::vector<size_t> chunk;
            uint32_t count = 0;
            for (const size_t atomIndex : component) {
                const Atom& atom = atoms[atomIndex];
                if (atom.m_barrier) {
                    if (!chunk.empty()) {
                        emitGroup(chunk);
                        chunk.clear();
                        count = 0;
                    }
                    emitGroup(std::vector<size_t>{atomIndex});
                    built.back().m_group.m_barrier = true;
                    continue;
                }
                const uint32_t atomCost = std::max(1U, atom.m_assigns);
                if (!chunk.empty() && count + atomCost > groupSize) {
                    emitGroup(chunk);
                    chunk.clear();
                    count = 0;
                }
                chunk.emplace_back(atomIndex);
                count += atomCost;
            }
            if (!chunk.empty()) emitGroup(chunk);
        }

        std::sort(built.begin(), built.end(),
                  [](const Built& ap, const Built& bp) { return ap.m_minAtom < bp.m_minAtom; });
        for (Built& item : built) {
            plan.m_groupIndices.emplace_back(m_groups.size());
            m_groups.emplace_back(std::move(item.m_group));
        }
    }

    void buildSingleGroup(CfuncPlan& plan) {
        Group group;
        group.m_region = plan.m_region;
        group.m_funcp = plan.m_funcp;
        group.m_runPropagate = true;
        group.m_activityBlock = true;
        for (AstNodeStmt* stmtp = plan.m_funcp->stmtsp(); stmtp;
             stmtp = VN_AS(stmtp->nextp(), NodeStmt)) {
            VscpSet reads;
            VscpSet writeSet;
            uint32_t assigns = 0;
            ActivityAccessVisitor{stmtp, reads, writeSet, assigns};
            std::vector<AstVarScope*> writes(writeSet.begin(), writeSet.end());
            std::sort(writes.begin(), writes.end(), varScopeLess);
            group.m_writes.insert(writes.begin(), writes.end());
            group.m_stmtReads.emplace_back(std::move(reads));
            group.m_stmtWrites.emplace_back(writes);
            group.m_stmtps.emplace_back(stmtp);
            group.m_assigns += assigns;
        }
        for (AstVarScope* const vscp : group.m_writes) {
            if (isTrackedVar(vscp)) group.m_trackedWrites.emplace(vscp);
        }
        plan.m_groupIndices.emplace_back(m_groups.size());
        m_groups.emplace_back(std::move(group));
    }

    bool addPlan(AstCFunc* funcp, Region region, uint32_t callsInParent,
                 const std::unordered_map<const AstCFunc*, uint32_t>& totalCalls) {
        CfuncSet& funcSet = region == Region::ACT ? m_actFuncs : m_blockFuncs;
        if (callsInParent != 1 || totalCalls.at(funcp) != 1) return false;
        if (funcSet.count(funcp) || m_actFuncs.count(funcp)) return false;
        if (region == Region::NBA && !funcp->activityBlock()) return false;
        if (funcp->entryPoint() || funcp->dpiImportWrapper()) return false;
        if (funcp->rtnTypeVoid() != "void") return false;
        AstNodeStmt* const bodyp = funcp->stmtsp();
        if (!bodyp) return false;
        if (!ActivityGatableVisitor{bodyp}.gatable()) return false;
        CfuncPlan plan;
        plan.m_funcp = funcp;
        plan.m_region = region;
        m_plans.emplace_back(std::move(plan));
        if (region == Region::NBA) {
            buildSingleGroup(m_plans.back());
        } else {
            buildPlanGroups(m_plans.back());
        }
        funcSet.emplace(funcp);
        return true;
    }

    bool addInputPlan(AstCFunc* funcp, uint32_t callsInParent,
                      const std::unordered_map<const AstCFunc*, uint32_t>& totalCalls) {
        if (m_atomic || callsInParent != 1 || totalCalls.at(funcp) != 1) return false;
        if (m_actFuncs.count(funcp)) return false;
        if (funcp->entryPoint() || funcp->dpiImportWrapper()) return false;
        if (funcp->rtnTypeVoid() != "void" || !funcp->stmtsp()) return false;
        CfuncPlan plan;
        plan.m_funcp = funcp;
        plan.m_region = Region::NBA;
        plan.m_inputGated = true;
        const size_t firstGroup = m_groups.size();
        m_plans.emplace_back(std::move(plan));
        buildPlanGroups(m_plans.back());
        bool anyGated = false;
        for (const size_t index : m_plans.back().m_groupIndices) {
            if (!m_groups[index].m_seed) {
                anyGated = true;
                break;
            }
        }
        if (!anyGated) {
            m_groups.resize(firstGroup);
            m_plans.pop_back();
            return false;
        }
        m_inputPlanGroups += m_plans.back().m_groupIndices.size();
        ++m_inputPlans;
        return true;
    }

    void collectActPlans(AstCFunc* actBodyp,
                         const std::unordered_map<const AstCFunc*, uint32_t>& totalCalls) {
        std::vector<AstCFunc*> callees;
        ActivityCallVisitor{actBodyp->stmtsp(), callees};
        std::unordered_map<const AstCFunc*, uint32_t> actCalls;
        for (AstCFunc* const funcp : callees) ++actCalls[funcp];

        std::unordered_set<const AstCFunc*> seen;
        for (AstCFunc* const funcp : callees) {
            if (!seen.emplace(funcp).second) continue;
            addPlan(funcp, Region::ACT, actCalls[funcp], totalCalls);
        }
    }

    std::vector<size_t>
    registerMtaskCallees(AstCFunc* mtaskp, const std::vector<AstCFunc*>& callees,
                         const std::unordered_map<const AstCFunc*, uint32_t>& mtaskCalls,
                         const std::unordered_map<const AstCFunc*, uint32_t>& totalCalls,
                         std::unordered_set<const AstCFunc*>& seen) {
        std::vector<size_t> groups;
        for (AstCFunc* const funcp : callees) {
            if (!seen.emplace(funcp).second) continue;
            const auto ownerIt = m_funcOwners.find(funcp);
            if (ownerIt == m_funcOwners.end()) {
                m_funcOwners.emplace(funcp, mtaskp);
            } else if (ownerIt->second != mtaskp) {
                ownerIt->second = nullptr;
            }
            if (m_actFuncs.count(funcp) || funcp->entryPoint() || funcp->dpiImportWrapper()
                || funcp->rtnTypeVoid() != "void") {
                continue;
            }
            m_nbaFuncs.emplace(funcp);
            if (!funcp->activityBlock()) continue;
            const size_t planIndex = m_plans.size();
            if (!addPlan(funcp, Region::NBA, mtaskCalls.at(funcp), totalCalls)) continue;
            groups.emplace_back(m_plans[planIndex].m_groupIndices.front());
        }
        return groups;
    }

    void collectMtaskCallees(const std::unordered_map<const AstCFunc*, uint32_t>& totalCalls) {
        const AstExecGraph* const execGraphp = m_netlistp->nbaExecGraphp();
        if (!execGraphp) return;
        for (AstCCall* const callp : execGraphp->callspList()) {
            AstCFunc* const mtaskp = callp->funcp();
            if (!mtaskp->stmtsp()) continue;
            std::vector<AstCFunc*> callees;
            ActivityCallVisitor{mtaskp->stmtsp(), callees};
            std::unordered_map<const AstCFunc*, uint32_t> mtaskCalls;
            for (AstCFunc* const funcp : callees) ++mtaskCalls[funcp];
            std::unordered_set<const AstCFunc*> seen;
            const std::vector<size_t> mtaskGroups
                = registerMtaskCallees(mtaskp, callees, mtaskCalls, totalCalls, seen);
            bool allBlocks = !mtaskGroups.empty();
            for (const AstCFunc* const funcp : seen) {
                if (!m_blockFuncs.count(funcp)) {
                    allBlocks = false;
                    break;
                }
            }
            if (allBlocks && ActivityBlockCallVisitor{mtaskp->stmtsp(), m_blockFuncs}.ok()) {
                m_mtaskGroups.emplace(mtaskp, mtaskGroups);
            }
        }
    }

    void collectNbaFuncs(AstCFunc* nbaBodyp,
                         const std::unordered_map<const AstCFunc*, uint32_t>& totalCalls) {
        std::vector<AstCFunc*> callees;
        ActivityCallVisitor{nbaBodyp->stmtsp(), callees};
        std::unordered_map<const AstCFunc*, uint32_t> nbaCalls;
        for (AstCFunc* const funcp : callees) ++nbaCalls[funcp];

        std::unordered_set<const AstCFunc*> seen;
        for (AstCFunc* const funcp : callees) {
            if (!seen.emplace(funcp).second) continue;
            if (m_actFuncs.count(funcp)) continue;
            if (totalCalls.at(funcp) != nbaCalls[funcp]) continue;
            if (funcp->entryPoint() || funcp->dpiImportWrapper()) continue;
            if (funcp->rtnTypeVoid() != "void") continue;
            m_nbaFuncs.emplace(funcp);
            if (funcp->activityBlock()) {
                addPlan(funcp, Region::NBA, nbaCalls[funcp], totalCalls);
            } else if (!m_plans.empty() && v3Global.opt.optActivityNba()) {
                // Input-gated NBA groups are an extension of ACT instrumentation;
                // do not introduce activity logic into a design that has none.
                addInputPlan(funcp, nbaCalls[funcp], totalCalls);
            }
        }
    }

    void collectOnceFuncs(AstCFunc* const bodyp,
                          const std::unordered_map<const AstCFunc*, uint32_t>& totalCalls) {
        if (!bodyp || bodyp->isCoroutine()) return;
        std::vector<AstCFunc*> callees;
        ActivityCallVisitor{bodyp->stmtsp(), callees};
        std::unordered_map<const AstCFunc*, uint32_t> onceCalls;
        for (AstCFunc* const funcp : callees) ++onceCalls[funcp];
        std::unordered_set<const AstCFunc*> seen;
        m_onceFuncs.emplace(bodyp);
        for (AstCFunc* const funcp : callees) {
            if (!seen.emplace(funcp).second) continue;
            // A suspendable process runs more than once, as the timing scheduler
            // resumes its coroutine, so its writes are not constant after the
            // first call. Other initial sub-functions remain one-shot.
            if (funcp->isCoroutine()) continue;
            if (totalCalls.at(funcp) != onceCalls[funcp]) continue;
            m_onceFuncs.emplace(funcp);
        }
    }

    bool writersKnown(const CfuncSet& writers) const {
        if (writers.empty()) return false;
        for (const AstCFunc* const funcp : writers) {
            if (!m_actFuncs.count(funcp) && !m_nbaFuncs.count(funcp)
                && !m_onceFuncs.count(funcp)) {
                return false;
            }
        }
        return true;
    }

    bool hasNbaWriter(const CfuncSet& writers) const {
        for (const AstCFunc* const funcp : writers) {
            if (m_nbaFuncs.count(funcp)) return true;
        }
        return false;
    }

    bool hasOnceWriter(const CfuncSet& writers) const {
        for (const AstCFunc* const funcp : writers) {
            if (m_onceFuncs.count(funcp)) return true;
        }
        return false;
    }

    void analyzeGroups() {
        std::unordered_map<AstVarScope*, std::vector<size_t>> groupWriters;
        for (size_t i = 0; i < m_groups.size(); ++i) {
            for (AstVarScope* const vscp : m_groups[i].m_writes) {
                groupWriters[vscp].emplace_back(i);
            }
        }

        for (size_t i = 0; i < m_groups.size(); ++i) {
            Group& group = m_groups[i];

            if (group.m_inputGated) {
                VscpSet reads;
                for (const VscpSet& stmtReads : group.m_stmtReads) {
                    reads.insert(stmtReads.begin(), stmtReads.end());
                }
                // Skipping a group may not leave an output stale from another
                // writer that ran in the meantime.
                for (AstVarScope* const vscp : group.m_writes) {
                    const auto wit = m_varWriters.find(vscp);
                    if (wit == m_varWriters.end()) {
                        group.m_seed = true;
                        break;
                    }
                    bool sawSelf = false;
                    for (const AstCFunc* const writerp : wit->second) {
                        if (writerp == group.m_funcp) {
                            sawSelf = true;
                        } else if (!m_onceFuncs.count(writerp)) {
                            group.m_seed = true;
                            break;
                        }
                    }
                    if (group.m_seed || !sawSelf) {
                        group.m_seed = true;
                        break;
                    }
                }
                // Values written only by this region are its own state, not
                // inputs. Values that can also be written externally must
                // still be compared.
                for (AstVarScope* const vscp : group.m_writes) {
                    if (!isExternallyWritable(vscp) && !vscp->varp()->isIO()) {
                        reads.erase(vscp);
                    }
                }
                group.m_inputs = std::move(reads);
                // The group compares these values to shadows, so each must have
                // a representation that can be compared cheaply.
                uint64_t bits = 0;
                for (AstVarScope* const vscp : group.m_inputs) {
                    if (!isTrackedVar(vscp)) {
                        group.m_seed = true;
                        break;
                    }
                    bits += vscp->dtypep()->width();
                }
                const uint64_t words = (bits + ACTIVITY_WORD_BITS - 1) / ACTIVITY_WORD_BITS;
                const uint64_t gateCost = words + group.m_inputs.size();
                if (bits > 4096 || group.m_instrs < 64 || group.m_instrs < 16 * gateCost) {
                    group.m_seed = true;
                }
                continue;
            }

            group.m_inputs = computeInputs(group);
            bool anyUnsafe = false;
            std::vector<size_t> earlierWriters;
            VscpSet regInputs;
            for (AstVarScope* const vscp : group.m_inputs) {
                if (isExternallyWritable(vscp)) {
                    anyUnsafe = true;
                    continue;
                }
                const auto wit = m_varWriters.find(vscp);
                const CfuncSet* const writersp
                    = wit == m_varWriters.end() ? nullptr : &wit->second;
                if (!writersp || !writersKnown(*writersp)) {
                    anyUnsafe = true;
                    continue;
                }
                const bool nbaWriter = hasNbaWriter(*writersp);
                const bool onceWriter = hasOnceWriter(*writersp);
                bool hasEarlier = false;
                bool hasLater = false;
                bool hasCrossAct = false;
                size_t nEarlier = 0;
                size_t nBlockWriters = 0;
                size_t nBlockEarlier = 0;
                for (const AstCFunc* const funcp : *writersp) {
                    if (funcp->activityBlock()) ++nBlockWriters;
                }
                const auto gwit = groupWriters.find(vscp);
                if (gwit != groupWriters.end()) {
                    for (const size_t writer : gwit->second) {
                        const Region writerRegion = m_groups[writer].m_region;
                        const bool blockWriter = m_groups[writer].m_activityBlock;
                        if (writerRegion == group.m_region) {
                            if (writer < i) {
                                hasEarlier = true;
                                ++nEarlier;
                                earlierWriters.emplace_back(writer);
                                if (blockWriter) ++nBlockEarlier;
                            } else if (writer > i) {
                                hasLater = true;
                            }
                        } else if (writerRegion == Region::ACT && group.m_region == Region::NBA) {
                            hasCrossAct = true;
                            earlierWriters.emplace_back(writer);
                        }
                    }
                }
                if (nBlockWriters != nBlockEarlier) anyUnsafe = true;
                if (hasLater) {
                    if (group.m_region != Region::NBA || !nbaWriter || !isTrackedVar(vscp)) {
                        anyUnsafe = true;
                    }
                }
                if (hasEarlier && !isTrackedVar(vscp)) anyUnsafe = true;
                if (nbaWriter && !isTrackedVar(vscp)) anyUnsafe = true;
                if (!hasEarlier && !hasCrossAct && !nbaWriter && !onceWriter) anyUnsafe = true;
                if (nEarlier > MAX_WRITERS_PER_INPUT) anyUnsafe = true;
                if (nbaWriter && isTrackedVar(vscp)) regInputs.emplace(vscp);
            }

            bool publicWrite = false;
            for (AstVarScope* const vscp : group.m_writes) {
                if (isExternallyVisible(vscp)) {
                    publicWrite = true;
                    break;
                }
            }

            group.m_seed = group.m_barrier || anyUnsafe || publicWrite;

            if (!group.m_seed) {
                group.m_regInputs.insert(regInputs.begin(), regInputs.end());
                for (const size_t writer : earlierWriters) {
                    Group& producer = m_groups[writer];
                    producer.m_succs.emplace_back(static_cast<uint32_t>(i));
                    if (!producer.m_runPropagate) producer.m_trackChanges = true;
                    for (AstVarScope* const inputp : group.m_inputs) {
                        if (producer.m_writes.count(inputp)) {
                            producer.m_trackedOutputs.emplace(inputp);
                            group.m_hasProducer = true;
                        }
                    }
                }
            }
        }

        // Every non-seed group must have a reliable activation source: a
        // predecessor that compares the values this group reads, or a register
        // change bit. Otherwise run the group on every call rather than risk
        // leaving it inactive forever.
        for (Group& group : m_groups) {
            if (!group.m_inputGated && !group.m_seed && !group.m_hasProducer
                && group.m_regInputs.empty()) {
                group.m_seed = true;
            }
        }
    }

    void assignGroupBits() {
        uint32_t totalGroups = 0;
        for (Group& group : m_groups) {
            if (group.m_inputGated) continue;
            if (m_atomic) {
                group.m_word = totalGroups;
                group.m_bit = 0;
            } else {
                group.m_word = totalGroups / ACTIVITY_WORD_BITS;
                group.m_bit = totalGroups % ACTIVITY_WORD_BITS;
            }
            ++totalGroups;
        }
    }

    void assignRegBits() {
        std::vector<AstVarScope*> regVars;
        std::unordered_set<AstVarScope*> seen;
        for (const Group& group : m_groups) {
            if (group.m_seed) continue;
            for (AstVarScope* const vscp : group.m_regInputs) {
                if (seen.emplace(vscp).second) regVars.emplace_back(vscp);
            }
        }
        std::sort(regVars.begin(), regVars.end(), varScopeLess);
        for (size_t i = 0; i < regVars.size(); ++i) {
            m_regBits.emplace(regVars[i], static_cast<uint32_t>(i));
        }
        for (Group& group : m_groups) {
            if (group.m_seed) continue;
            for (AstVarScope* const vscp : group.m_regInputs) {
                const uint32_t index = m_regBits.at(vscp);
                if (m_atomic) {
                    group.m_regMasks[index] |= 1u;
                } else {
                    group.m_regMasks[index / ACTIVITY_WORD_BITS]
                        |= 1u << (index % ACTIVITY_WORD_BITS);
                }
            }
        }
    }

    void buildSuccMasks() {
        for (Group& group : m_groups) {
            for (const uint32_t succ : group.m_succs) {
                const Group& succGroup = m_groups[succ];
                group.m_succMasks[succGroup.m_word] |= 1u << succGroup.m_bit;
            }
        }
    }

    bool compactPossible() const {
        if (!m_atomic || m_groups.empty()) return false;
        for (const Group& group : m_groups) {
            if (group.m_region != Region::NBA) return false;
            if (group.m_inputGated) return false;
            if (group.m_seed) return false;
            if (group.m_regInputs.empty()) return false;
            if (!group.m_succs.empty()) return false;
            for (AstVarScope* const vscp : group.m_regInputs) {
                const auto writersIt = m_varWriters.find(vscp);
                if (writersIt == m_varWriters.end()) return false;
                size_t nWriters = 0;
                for (const AstCFunc* const writerp : writersIt->second) {
                    if (m_onceFuncs.count(writerp)) continue;
                    if (!m_nbaFuncs.count(writerp)) return false;
                    const auto ownerIt = m_funcOwners.find(writerp);
                    if (ownerIt == m_funcOwners.end() || !ownerIt->second) return false;
                    ++nWriters;
                }
                if (nWriters != 1) return false;
            }
        }
        return true;
    }

    void assignCompactRegBits() {
        std::vector<AstVarScope*> regVars;
        std::unordered_set<AstVarScope*> seen;
        for (const Group& group : m_groups) {
            for (AstVarScope* const vscp : group.m_regInputs) {
                if (seen.emplace(vscp).second) regVars.emplace_back(vscp);
            }
        }
        std::sort(regVars.begin(), regVars.end(), varScopeLess);
        for (size_t i = 0; i < regVars.size(); ++i) {
            AstVarScope* const vscp = regVars[i];
            m_compactRegBits.emplace(vscp, static_cast<uint32_t>(i));
            for (const AstCFunc* const writerp : m_varWriters.at(vscp)) {
                if (m_onceFuncs.count(writerp)) continue;
                m_funcRegBits[const_cast<AstCFunc*>(writerp)].emplace(vscp,
                                                                      static_cast<uint32_t>(i));
            }
        }
        m_compactRegs = static_cast<uint32_t>(regVars.size());
        for (Group& group : m_groups) {
            for (AstVarScope* const vscp : group.m_regInputs) {
                group.m_gateEdges.emplace_back(
                    GateEdge{m_compactRegBits.at(vscp), m_compactSeens++});
            }
        }
    }

    AstNodeStmt* newCompactChgUpdate(FileLine* flp, AstVarScope* vscp, AstVarScope* shadowp,
                                     uint32_t regIndex) {
        AstNodeExpr* const changedp = new AstNeq{flp, new AstVarRef{flp, vscp, VAccess::READ},
                                                 new AstVarRef{flp, shadowp, VAccess::READ}};
        AstIf* const ifp = new AstIf{flp, changedp};
        ifp->addThensp(new AstAssign{
            flp, newWordRef(flp, m_regGenVscp, regIndex, VAccess::WRITE),
            new AstAdd{flp, newWordRef(flp, m_regGenVscp, regIndex, VAccess::READ),
                       new AstConst{flp, AstConst::WidthedValue{}, ACTIVITY_WORD_BITS, 1}}});
        AstNodeStmt* const headp = ifp;
        return AstNode::addNext(headp, newShadowUpdate(flp, vscp, shadowp));
    }

    AstNodeStmt* newCompactEntry(FileLine* flp) {
        AstIf* const initIfp
            = new AstIf{flp, new AstNot{flp, new AstVarRef{flp, m_initedVscp, VAccess::READ}}};
        initIfp->addThensp(new AstAssign{flp, new AstVarRef{flp, m_initedVscp, VAccess::WRITE},
                                         new AstConst{flp, AstConst::BitTrue{}}});
        initIfp->addThensp(newFill(flp, m_seenVscp, ~0U));
        initIfp->addThensp(newFill(flp, m_regGenVscp, 0U));
        return initIfp;
    }

    void prependCompactEntry(AstCFunc* nbaBodyp) {
        prependStmt(nbaBodyp, newCompactEntry(nbaBodyp->fileline()));
    }

    AstNodeExpr* newMtaskGate(FileLine* flp, const std::vector<size_t>& groups) {
        AstNodeExpr* condp = nullptr;
        for (const size_t groupIndex : groups) {
            AstNodeExpr* const groupp = newGroupGate(flp, groupIndex);
            condp = condp ? static_cast<AstNodeExpr*>(new AstOr{flp, condp, groupp}) : groupp;
        }
        UASSERT_OBJ(condp, m_netlistp, "Activity group without a gate condition");
        return condp;
    }

    void newMtaskActive(AstCFunc* mtaskp, AstNodeExpr* condp) {
        FileLine* const flp = mtaskp->fileline();
        AstCFunc* const activep
            = new AstCFunc{flp, mtaskp->name() + "__active", mtaskp->scopep(), "bool"};
        activep->isLoose(true);
        activep->voidSelf(true);
        activep->dontCombine(true);
        activep->declPrivate(true);
        activep->addStmtsp(new AstCReturn{flp, condp});
        AstScope* const scopep
            = mtaskp->scopep() ? mtaskp->scopep() : m_netlistp->topScopep()->scopep();
        scopep->addBlocksp(activep);
        AstExecGraph* const execGraphp = m_netlistp->nbaExecGraphp();
        if (execGraphp) {
            for (AstCCall* const callp : execGraphp->callspList()) {
                if (callp->funcp() == mtaskp) {
                    callp->activityFuncp(activep);
                    break;
                }
            }
        }
        ++m_activeMtasks;
    }

    bool callsForeignActivityBlock(AstCFunc* mtaskp, AstCFunc* funcp, CfuncSet& seen) {
        if (!seen.emplace(funcp).second) return false;
        std::vector<AstCFunc*> callees;
        ActivityCallVisitor{funcp->stmtsp(), callees};
        for (AstCFunc* const calleep : callees) {
            if (m_blockFuncs.count(calleep)) {
                const auto ownerIt = m_funcOwners.find(calleep);
                if (ownerIt == m_funcOwners.end() || ownerIt->second != mtaskp) return true;
                continue;
            }
            if (callsForeignActivityBlock(mtaskp, calleep, seen)) return true;
        }
        return false;
    }

    void addCompactMtaskGates() {
        AstExecGraph* const execGraphp = m_netlistp->nbaExecGraphp();
        bool canPrune = execGraphp && !m_mtaskGroups.empty();
        if (execGraphp) {
            for (const AstCCall* const callp : execGraphp->callspList()) {
                if (m_mtaskGroups.count(callp->funcp())) continue;
                CfuncSet seen;
                if (callsForeignActivityBlock(callp->funcp(), callp->funcp(), seen)) {
                    // A predicate-less MTask could clear another MTask's activity bit.
                    canPrune = false;
                    break;
                }
            }
            execGraphp->activityPrune(canPrune);
        }
        for (const auto& pair : m_mtaskGroups) {
            AstCFunc* const mtaskp = const_cast<AstCFunc*>(pair.first);
            FileLine* const flp = mtaskp->fileline();
            AstNodeStmt* const bodyp = mtaskp->stmtsp();
            UASSERT_OBJ(bodyp, mtaskp, "Activity block without statements");
            AstIf* const ifp = new AstIf{flp, newMtaskGate(flp, pair.second)};
            bodyp->unlinkFrBackWithNext();
            ifp->addThensp(bodyp);
            mtaskp->addStmtsp(ifp);
            newMtaskActive(mtaskp, newMtaskGate(flp, pair.second));
        }
    }

    static bool isTlsCStmt(const AstCStmt* nodep) {
        for (const AstNode* nodeup = nodep->nodesp(); nodeup; nodeup = nodeup->nextp()) {
            const AstText* const textp = VN_CAST(nodeup, Text);
            if (!textp) continue;
            if (textp->text().find("Verilated::mtaskId") != std::string::npos) return true;
            if (textp->text().find("Verilated::endOfThreadMTask") != std::string::npos) {
                return true;
            }
        }
        return false;
    }

    bool mtaskStmtsPrunable(AstNodeStmt* stmtp, std::vector<size_t>& groups,
                            const std::unordered_map<const AstCFunc*, size_t>& planByFunc) {
        for (; stmtp; stmtp = VN_AS(stmtp->nextp(), NodeStmt)) {
            if (!mtaskStmtPrunable(stmtp, groups, planByFunc)) return false;
        }
        return true;
    }

    bool mtaskStmtPrunable(AstNodeStmt* stmtp, std::vector<size_t>& groups,
                           const std::unordered_map<const AstCFunc*, size_t>& planByFunc) {
        if (!stmtp) return true;
        if (VN_IS(stmtp, Comment)) return true;
        if (AstBegin* const beginp = VN_CAST(stmtp, Begin)) {
            return mtaskStmtsPrunable(beginp->stmtsp(), groups, planByFunc);
        }
        if (AstIf* const ifp = VN_CAST(stmtp, If)) {
            std::vector<AstCFunc*> condCalls;
            ActivityCallVisitor{ifp->condp(), condCalls};
            if (!condCalls.empty()) return false;
            return mtaskStmtsPrunable(ifp->thensp(), groups, planByFunc)
                   && mtaskStmtsPrunable(ifp->elsesp(), groups, planByFunc);
        }
        if (AstStmtExpr* const stmtExprp = VN_CAST(stmtp, StmtExpr)) {
            const AstCCall* const callp = VN_CAST(stmtExprp->exprp(), CCall);
            if (!callp) return false;
            const auto planIt = planByFunc.find(callp->funcp());
            if (planIt == planByFunc.end()) return false;
            const CfuncPlan& plan = m_plans[planIt->second];
            if (plan.m_inputGated || plan.m_region != Region::NBA) return false;
            for (const size_t groupIndex : plan.m_groupIndices) {
                const Group& group = m_groups[groupIndex];
                if (group.m_seed || group.m_inputGated) return false;
                groups.emplace_back(groupIndex);
            }
            return true;
        }
        if (const AstCStmt* const cstmtp = VN_CAST(stmtp, CStmt)) return isTlsCStmt(cstmtp);
        return false;
    }

    void addNonCompactMtaskPredicates() {
        AstExecGraph* const execGraphp = m_netlistp->nbaExecGraphp();
        if (!execGraphp || !m_bitsVscp) return;
        std::unordered_map<const AstCFunc*, size_t> planByFunc;
        for (size_t i = 0; i < m_plans.size(); ++i) { planByFunc.emplace(m_plans[i].m_funcp, i); }
        for (AstCCall* const callp : execGraphp->callspList()) {
            if (callp->activityFuncp()) continue;
            std::vector<size_t> groups;
            const bool prunable = mtaskStmtsPrunable(callp->funcp()->stmtsp(), groups, planByFunc);
            if (!prunable || groups.empty()) continue;
            std::map<uint32_t, uint32_t> masks;
            for (const size_t groupIndex : groups) {
                const Group& group = m_groups[groupIndex];
                masks[group.m_word] |= 1u << group.m_bit;
            }
            FileLine* const flp = callp->fileline();
            AstNodeExpr* condp = nullptr;
            for (const auto& pair : masks) {
                AstNodeExpr* const termp = new AstNeq{
                    flp,
                    new AstAnd{flp, newWordRef(flp, m_bitsVscp, pair.first, VAccess::READ),
                               new AstConst{flp, AstConst::WidthedValue{}, ACTIVITY_WORD_BITS,
                                            pair.second}},
                    new AstConst{flp, AstConst::WidthedValue{}, ACTIVITY_WORD_BITS, 0}};
                condp = condp ? static_cast<AstNodeExpr*>(new AstLogOr{flp, condp, termp}) : termp;
            }
            UASSERT_OBJ(condp, callp, "MTask predicate without a condition");
            newMtaskActive(callp->funcp(), condp);
            ++m_nonCompactMtasks;
        }
    }

    AstVarScope* getShadow(AstVarScope* vscp) {
        const auto it = m_shadowVscps.find(vscp);
        if (it != m_shadowVscps.end()) return it->second;
        AstVarScope* const shadowp
            = newTopTemp("__VactOld_" + cvtToStr(m_shadowNum++), vscp->dtypep());
        m_shadowVscps.emplace(vscp, shadowp);
        return shadowp;
    }

    AstVarScope* getRegShadow(AstVarScope* vscp) {
        const auto it = m_regShadowVscps.find(vscp);
        if (it != m_regShadowVscps.end()) return it->second;
        AstVarScope* const shadowp
            = newTopTemp("__VactRegOld_" + cvtToStr(m_regShadowNum++), vscp->dtypep());
        m_regShadowVscps.emplace(vscp, shadowp);
        return shadowp;
    }

    // Keep the change test branchless; a conditional store mispredicts when activity is sparse.
    static AstNodeStmt* newChgUpdate(FileLine* flp, AstVarScope* chgVscp, AstVarScope* vscp,
                                     AstVarScope* shadowp) {
        AstNodeExpr* const changedp = new AstNeq{flp, new AstVarRef{flp, vscp, VAccess::READ},
                                                 new AstVarRef{flp, shadowp, VAccess::READ}};
        return new AstAssign{flp, new AstVarRef{flp, chgVscp, VAccess::WRITE},
                             new AstOr{flp, new AstVarRef{flp, chgVscp, VAccess::READ}, changedp}};
    }

    static AstNodeStmt* newShadowUpdate(FileLine* flp, AstVarScope* vscp, AstVarScope* shadowp) {
        return new AstAssign{flp, new AstVarRef{flp, shadowp, VAccess::WRITE},
                             new AstVarRef{flp, vscp, VAccess::READ}};
    }

    AstNodeStmt* newRegChgUpdate(FileLine* flp, AstVarScope* vscp, AstVarScope* shadowp,
                                 uint32_t index) {
        AstNodeExpr* const changedp = new AstNeq{flp, new AstVarRef{flp, vscp, VAccess::READ},
                                                 new AstVarRef{flp, shadowp, VAccess::READ}};
        if (m_atomic) {
            return new AstAssign{
                flp, newWordRef(flp, m_regBitsVscp, index, VAccess::WRITE),
                new AstCCast{flp, changedp, ACTIVITY_WORD_BITS, ACTIVITY_WORD_BITS}};
        }
        AstNodeExpr* const castp
            = new AstCCast{flp, changedp, ACTIVITY_WORD_BITS, ACTIVITY_WORD_BITS};
        AstNodeExpr* const shiftedp
            = new AstShiftL{flp, castp,
                            new AstConst{flp, AstConst::WidthedValue{}, ACTIVITY_WORD_BITS,
                                         index % ACTIVITY_WORD_BITS}};
        return new AstAssign{
            flp, newWordRef(flp, m_regBitsVscp, index / ACTIVITY_WORD_BITS, VAccess::WRITE),
            new AstOr{flp,
                      newWordRef(flp, m_regBitsVscp, index / ACTIVITY_WORD_BITS, VAccess::READ),
                      shiftedp}};
    }

    void rebuildCfunc(CfuncPlan& plan) {
        FileLine* const flp = plan.m_funcp->fileline();
        if (plan.m_inputGated) {
            AstNodeStmt* newHeadp = nullptr;
            bool anyGated = false;
            for (const size_t index : plan.m_groupIndices) {
                Group& group = m_groups[index];
                if (group.m_seed) {
                    for (AstNodeStmt* const stmtp : group.m_stmtps) {
                        stmtp->unlinkFrBack();
                        newHeadp = AstNode::addNext(newHeadp, stmtp);
                    }
                    continue;
                }
                anyGated = true;
                std::vector<AstVarScope*> inputs(group.m_inputs.begin(), group.m_inputs.end());
                std::sort(inputs.begin(), inputs.end(), varScopeLess);
                AstNodeExpr* condp
                    = new AstNot{flp, new AstVarRef{flp, plan.m_initVscp, VAccess::READ}};
                std::vector<AstVarScope*> shadows;
                for (AstVarScope* const inputp : inputs) {
                    AstVarScope* const shadowp
                        = newTopTemp("__VactInOld_" + cvtToStr(m_shadowNum++), inputp->dtypep());
                    shadows.emplace_back(shadowp);
                    AstNodeExpr* const termp
                        = new AstNeq{flp, new AstVarRef{flp, inputp, VAccess::READ},
                                     new AstVarRef{flp, shadowp, VAccess::READ}};
                    condp = new AstLogOr{flp, condp, termp};
                }
                group.m_disabledp = newInitTemp("__VactDis_" + cvtToStr(m_regShadowNum++));
                group.m_runp = newTopTemp("__VactRun_" + cvtToStr(m_regShadowNum++), 8);
                group.m_epochp = newTopTemp("__VactEpoch_" + cvtToStr(m_regShadowNum++), 16);
                AstNodeExpr* const gatep = new AstLogOr{
                    flp, new AstVarRef{flp, group.m_disabledp, VAccess::READ}, condp};
                AstIf* const ifp = new AstIf{flp, gatep};

                // A region that runs on every call will not become inactive.
                // Stop comparing its inputs after a few runs, then retry later.
                AstIf* const disabledIfp
                    = new AstIf{flp, new AstVarRef{flp, group.m_disabledp, VAccess::READ}};
                disabledIfp->addThensp(new AstAssign{
                    flp, new AstVarRef{flp, group.m_epochp, VAccess::WRITE},
                    new AstAdd{flp, new AstVarRef{flp, group.m_epochp, VAccess::READ},
                               new AstConst{flp, AstConst::WidthedValue{}, 16, 1}}});
                AstIf* const expireIfp = new AstIf{
                    flp, new AstGte{flp, new AstVarRef{flp, group.m_epochp, VAccess::READ},
                                    new AstConst{flp, AstConst::WidthedValue{}, 16, 1024}}};
                expireIfp->addThensp(
                    new AstAssign{flp, new AstVarRef{flp, group.m_disabledp, VAccess::WRITE},
                                  new AstConst{flp, AstConst::BitFalse{}}});
                expireIfp->addThensp(
                    new AstAssign{flp, new AstVarRef{flp, group.m_runp, VAccess::WRITE},
                                  new AstConst{flp, AstConst::WidthedValue{}, 8, 0}});
                expireIfp->addThensp(
                    new AstAssign{flp, new AstVarRef{flp, group.m_epochp, VAccess::WRITE},
                                  new AstConst{flp, AstConst::WidthedValue{}, 16, 0}});
                disabledIfp->addThensp(expireIfp);

                AstNodeStmt* bookkeep = nullptr;
                for (size_t i = 0; i < inputs.size(); ++i) {
                    bookkeep
                        = AstNode::addNext(bookkeep, newShadowUpdate(flp, inputs[i], shadows[i]));
                }
                AstIf* const runIfp = new AstIf{
                    flp, new AstNot{flp, new AstVarRef{flp, group.m_runp, VAccess::READ}}};
                runIfp->addThensp(
                    new AstAssign{flp, new AstVarRef{flp, group.m_runp, VAccess::WRITE},
                                  new AstAdd{flp, new AstVarRef{flp, group.m_runp, VAccess::READ},
                                             new AstConst{flp, AstConst::WidthedValue{}, 8, 1}}});
                AstIf* const hotIfp = new AstIf{
                    flp, new AstGte{flp, new AstVarRef{flp, group.m_runp, VAccess::READ},
                                    new AstConst{flp, AstConst::WidthedValue{}, 8, 8}}};
                hotIfp->addThensp(
                    new AstAssign{flp, new AstVarRef{flp, group.m_disabledp, VAccess::WRITE},
                                  new AstConst{flp, AstConst::BitTrue{}}});
                hotIfp->addThensp(
                    new AstAssign{flp, new AstVarRef{flp, group.m_epochp, VAccess::WRITE},
                                  new AstConst{flp, AstConst::WidthedValue{}, 16, 0}});
                runIfp->addThensp(hotIfp);
                AstIf* const firstIfp = new AstIf{
                    flp, new AstNot{flp, new AstVarRef{flp, plan.m_initVscp, VAccess::READ}}};
                firstIfp->addThensp(
                    new AstAssign{flp, new AstVarRef{flp, group.m_runp, VAccess::WRITE},
                                  new AstConst{flp, AstConst::WidthedValue{}, 8, 0}});
                firstIfp->addThensp(
                    new AstAssign{flp, new AstVarRef{flp, group.m_epochp, VAccess::WRITE},
                                  new AstConst{flp, AstConst::WidthedValue{}, 16, 0}});
                firstIfp->addElsesp(runIfp);
                bookkeep = AstNode::addNext(bookkeep, firstIfp);
                disabledIfp->addElsesp(bookkeep);
                ifp->addThensp(disabledIfp);

                for (AstNodeStmt* const stmtp : group.m_stmtps) {
                    stmtp->unlinkFrBack();
                    ifp->addThensp(stmtp);
                }
                ifp->addElsesp(new AstAssign{flp, new AstVarRef{flp, group.m_runp, VAccess::WRITE},
                                             new AstConst{flp, AstConst::WidthedValue{}, 8, 0}});
                newHeadp = AstNode::addNext(newHeadp, ifp);
            }
            if (anyGated) {
                newHeadp = AstNode::addNext(
                    newHeadp,
                    new AstAssign{flp, new AstVarRef{flp, plan.m_initVscp, VAccess::WRITE},
                                  new AstConst{flp, AstConst::BitTrue{}}});
            }
            plan.m_funcp->addStmtsp(newHeadp);
            return;
        }
        if (m_compactNba) {
            AstNodeStmt* newHeadp = nullptr;
            for (const size_t index : plan.m_groupIndices) {
                const Group& group = m_groups[index];
                AstNodeExpr* const condp = newGroupGate(flp, static_cast<uint32_t>(index));
                UASSERT_OBJ(condp, plan.m_funcp, "Activity group without a gate condition");
                AstIf* const groupIfp = new AstIf{flp, condp};
                newHeadp = AstNode::addNext(newHeadp, groupIfp);
                for (AstNodeStmt* const stmtp : group.m_stmtps) {
                    stmtp->unlinkFrBack();
                    groupIfp->addThensp(stmtp);
                }
                for (const GateEdge& edge : group.m_gateEdges) {
                    groupIfp->addThensp(new AstAssign{
                        flp, newWordRef(flp, m_seenVscp, edge.m_seen, VAccess::WRITE),
                        newWordRef(flp, m_regGenVscp, edge.m_reg, VAccess::READ)});
                }
            }
            plan.m_funcp->addStmtsp(newHeadp);
            return;
        }
        std::map<uint32_t, uint32_t> seedMasks;
        std::map<uint32_t, uint32_t> allMasks;
        for (const size_t index : plan.m_groupIndices) {
            const Group& group = m_groups[index];
            const uint32_t mask = 1u << group.m_bit;
            allMasks[group.m_word] |= mask;
            if (group.m_seed) seedMasks[group.m_word] |= mask;
        }

        AstNodeStmt* newHeadp = nullptr;
        AstIf* segmentp = nullptr;
        uint32_t segmentWord = 0;
        bool haveSegment = false;
        for (const size_t index : plan.m_groupIndices) {
            const Group& group = m_groups[index];
            if (!haveSegment || group.m_word != segmentWord) {
                segmentWord = group.m_word;
                haveSegment = true;
                segmentp = new AstIf{flp, newWordRef(flp, m_bitsVscp, segmentWord, VAccess::READ)};
                newHeadp = AstNode::addNext(newHeadp, segmentp);
            }
            AstIf* const groupIfp = new AstIf{
                flp, new AstAnd{flp, newWordRef(flp, m_bitsVscp, group.m_word, VAccess::READ),
                                new AstConst{flp, AstConst::WidthedValue{}, ACTIVITY_WORD_BITS,
                                             1u << group.m_bit}}};
            segmentp->addThensp(groupIfp);
            groupIfp->addThensp(newClearBit(flp, m_bitsVscp, group.m_word, 1u << group.m_bit));

            if (group.m_trackChanges) {
                groupIfp->addThensp(
                    new AstAssign{flp, new AstVarRef{flp, plan.m_chgVscp, VAccess::WRITE},
                                  new AstConst{flp, AstConst::BitFalse{}}});
            }
            for (size_t i = 0; i < group.m_stmtps.size(); ++i) {
                AstNodeStmt* const stmtp = group.m_stmtps[i];
                stmtp->unlinkFrBack();
                groupIfp->addThensp(stmtp);
                if (!group.m_trackChanges) continue;
                for (AstVarScope* const vscp : group.m_stmtWrites[i]) {
                    if (!group.m_trackedWrites.count(vscp)) continue;
                    if (!group.m_trackedOutputs.count(vscp)) continue;
                    AstVarScope* const shadowp = getShadow(vscp);
                    groupIfp->addThensp(newChgUpdate(flp, plan.m_chgVscp, vscp, shadowp));
                    groupIfp->addThensp(newShadowUpdate(flp, vscp, shadowp));
                }
            }

            if (group.m_runPropagate) {
                for (const auto& pair : group.m_succMasks) {
                    groupIfp->addThensp(newOrWord(flp, m_bitsVscp, pair.first, pair.second));
                }
            } else if (group.m_trackChanges) {
                AstIf* const succIfp
                    = new AstIf{flp, new AstVarRef{flp, plan.m_chgVscp, VAccess::READ}};
                for (const auto& pair : group.m_succMasks) {
                    succIfp->addThensp(newOrWord(flp, m_bitsVscp, pair.first, pair.second));
                }
                groupIfp->addThensp(succIfp);
            }
        }
        plan.m_funcp->addStmtsp(newHeadp);

        AstNodeStmt* startp = nullptr;
        for (const auto& pair : seedMasks) {
            startp = AstNode::addNext(startp, newOrWord(flp, m_bitsVscp, pair.first, pair.second));
        }
        AstIf* const initIfp
            = new AstIf{flp, new AstNot{flp, new AstVarRef{flp, plan.m_initVscp, VAccess::READ}}};
        initIfp->addThensp(new AstAssign{flp, new AstVarRef{flp, plan.m_initVscp, VAccess::WRITE},
                                         new AstConst{flp, AstConst::BitTrue{}}});
        for (const auto& pair : allMasks) {
            initIfp->addThensp(newOrWord(flp, m_bitsVscp, pair.first, pair.second));
        }
        startp = AstNode::addNext(startp, initIfp);
        prependStmt(plan.m_funcp, startp);
    }

    bool instrumentNbaFunc(AstCFunc* funcp) {
        if (funcp->activityBlock()) return false;
        bool instrumented = false;
        std::vector<AstNodeStmt*> stmtps;
        for (AstNodeStmt* stmtp = funcp->stmtsp(); stmtp;
             stmtp = VN_AS(stmtp->nextp(), NodeStmt)) {
            stmtps.emplace_back(stmtp);
        }
        FileLine* const flp = funcp->fileline();
        const auto funcBitsIt = m_compactNba ? m_funcRegBits.find(funcp) : m_funcRegBits.end();
        for (AstNodeStmt* const stmtp : stmtps) {
            if (m_compactNba && funcBitsIt != m_funcRegBits.end()) {
                AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign);
                AstVarRef* const lhsp = assignp ? VN_CAST(assignp->lhsp(), VarRef) : nullptr;
                AstVarRef* const rhsp = assignp ? VN_CAST(assignp->rhsp(), VarRef) : nullptr;
                if (assignp && lhsp && rhsp && lhsp->access().isWriteOnly()
                    && !VN_IS(assignp, AssignDly)) {
                    const auto bitIt = funcBitsIt->second.find(lhsp->varScopep());
                    if (bitIt != funcBitsIt->second.end()) {
                        AstVarScope* const vscp = lhsp->varScopep();
                        AstNodeExpr* const changedp
                            = new AstNeq{flp, new AstVarRef{flp, vscp, VAccess::READ},
                                         new AstVarRef{flp, rhsp->varScopep(), VAccess::READ}};
                        AstIf* const ifp = new AstIf{flp, changedp};
                        stmtp->unlinkFrBack();
                        ifp->addThensp(stmtp);
                        ifp->addThensp(new AstAssign{
                            flp, newWordRef(flp, m_regGenVscp, bitIt->second, VAccess::WRITE),
                            new AstAdd{flp,
                                       newWordRef(flp, m_regGenVscp, bitIt->second, VAccess::READ),
                                       new AstConst{flp, AstConst::WidthedValue{},
                                                    ACTIVITY_WORD_BITS, 1}}});
                        funcp->addStmtsp(ifp);
                        instrumented = true;
                        continue;
                    }
                }
            }
            VscpSet reads;
            VscpSet writeSet;
            uint32_t assigns = 0;
            ActivityAccessVisitor{stmtp, reads, writeSet, assigns};
            std::vector<AstVarScope*> writes(writeSet.begin(), writeSet.end());
            std::sort(writes.begin(), writes.end(), varScopeLess);
            stmtp->unlinkFrBack();
            funcp->addStmtsp(stmtp);
            for (AstVarScope* const vscp : writes) {
                if (m_compactNba) {
                    if (funcBitsIt == m_funcRegBits.end()) continue;
                    const auto bitIt = funcBitsIt->second.find(vscp);
                    if (bitIt == funcBitsIt->second.end()) continue;
                    AstVarScope* const shadowp = getRegShadow(vscp);
                    funcp->addStmtsp(newCompactChgUpdate(flp, vscp, shadowp, bitIt->second));
                    instrumented = true;
                    continue;
                }
                const auto it = m_regBits.find(vscp);
                if (it == m_regBits.end()) continue;
                AstVarScope* const shadowp = getRegShadow(vscp);
                funcp->addStmtsp(newRegChgUpdate(flp, vscp, shadowp, it->second));
                funcp->addStmtsp(newShadowUpdate(flp, vscp, shadowp));
                instrumented = true;
            }
        }
        return instrumented;
    }

    size_t instrumentNba() {
        size_t count = 0;
        for (const AstCFunc* const funcp : m_nbaFuncs) {
            if (instrumentNbaFunc(const_cast<AstCFunc*>(funcp))) ++count;
        }
        return count;
    }

    void prependActEntry(AstCFunc* actBodyp) {
        FileLine* const flp = actBodyp->fileline();
        AstNodeStmt* entryp = nullptr;
        if (m_regBitsVscp) {
            for (const Group& group : m_groups) {
                if (group.m_seed || group.m_regMasks.empty()) continue;
                AstNodeExpr* condp = nullptr;
                for (const auto& pair : group.m_regMasks) {
                    AstNodeExpr* const termp = new AstAnd{
                        flp, newWordRef(flp, m_regBitsVscp, pair.first, VAccess::READ),
                        new AstConst{flp, AstConst::WidthedValue{}, ACTIVITY_WORD_BITS,
                                     pair.second}};
                    condp
                        = condp ? static_cast<AstNodeExpr*>(new AstOr{flp, condp, termp}) : termp;
                }
                AstIf* const ifp = new AstIf{flp, condp};
                ifp->addThensp(newOrWord(flp, m_bitsVscp, group.m_word, 1u << group.m_bit));
                entryp = AstNode::addNext(entryp, ifp);
            }
            entryp = AstNode::addNext(entryp, newFill(flp, m_regBitsVscp, 0));
        }
        prependStmt(actBodyp, entryp);
    }

    void instrument() {
        AstCFunc* const actBodyp = m_netlistp->evalBodyFuncp(VEval::ACT);
        AstCFunc* const nbaBodyp = m_netlistp->evalBodyFuncp(VEval::NBA);
        if (!actBodyp && !nbaBodyp) return;

        std::unordered_map<const AstCFunc*, uint32_t> totalCalls;
        ActivityCallCounterVisitor{m_netlistp, totalCalls};

        if (actBodyp) collectActPlans(actBodyp, totalCalls);

        if (v3Global.opt.mtasks()) {
            collectMtaskCallees(totalCalls);
        } else {
            if (nbaBodyp) collectNbaFuncs(nbaBodyp, totalCalls);
        }
        collectOnceFuncs(m_netlistp->evalFuncp(VEval::STATIC), totalCalls);
        collectOnceFuncs(m_netlistp->evalFuncp(VEval::INITIAL), totalCalls);
        collectOnceFuncs(m_netlistp->evalFuncp(VEval::FINAL), totalCalls);

        if (m_plans.empty()) return;

        ActivityWriterVisitor{m_netlistp, m_varWriters};

        analyzeGroups();
        m_compactNba = compactPossible();
        if (m_compactNba) {
            assignCompactRegBits();
            m_regGenVscp = newBitArray("__VactRegGen", m_compactRegs * ACTIVITY_WORD_BITS, false);
            m_seenVscp = newBitArray("__VactSeen", m_compactSeens * ACTIVITY_WORD_BITS, false);
            m_initedVscp = newInitTemp("__VactInit_" + cvtToStr(m_compactNum++));
        } else {
            assignGroupBits();
            assignRegBits();
            buildSuccMasks();
            m_bitsVscp
                = newBitArray("__VactBits", static_cast<uint32_t>(m_groups.size()), m_atomic);
            if (!m_regBits.empty()) {
                const uint32_t regBits
                    = m_atomic ? static_cast<uint32_t>(m_regBits.size()) * ACTIVITY_WORD_BITS
                               : static_cast<uint32_t>(m_regBits.size());
                m_regBitsVscp = newBitArray("__VactRegBits", regBits, false);
            }
        }

        for (CfuncPlan& plan : m_plans) {
            if (!m_compactNba) {
                plan.m_initVscp = newInitTemp("__VactInit_" + cvtToStr(m_initNum++));
                plan.m_chgVscp = newTopTemp("__VactChg_" + cvtToStr(m_initNum++), 1);
            }
            rebuildCfunc(plan);
        }

        if (m_compactNba) {
            prependCompactEntry(nbaBodyp ? nbaBodyp : actBodyp);
        } else {
            prependActEntry(actBodyp ? actBodyp : nbaBodyp);
        }
        const size_t changeFunctions = instrumentNba();
        if (m_compactNba) addCompactMtaskGates();
        if (!m_compactNba) addNonCompactMtaskPredicates();

        size_t seedGroups = 0;
        size_t regGatedGroups = 0;
        size_t inputGatedGroups = 0;
        size_t inputSeedGroups = 0;
        size_t inputGatedBits = 0;
        uint64_t inputGatedInstrs = 0;
        size_t nbaGroups = 0;
        for (const Group& group : m_groups) {
            if (group.m_region == Region::NBA) ++nbaGroups;
            if (group.m_inputGated) {
                if (group.m_seed) {
                    ++inputSeedGroups;
                } else {
                    ++inputGatedGroups;
                    inputGatedInstrs += group.m_instrs;
                    for (AstVarScope* const inputp : group.m_inputs) {
                        inputGatedBits += static_cast<size_t>(inputp->dtypep()->width());
                    }
                }
            } else if (group.m_seed) {
                ++seedGroups;
            } else if (!group.m_regInputs.empty()) {
                ++regGatedGroups;
            }
        }
        V3Stats::addStat("Activity, Instrumented functions", m_plans.size() - m_inputPlans);
        V3Stats::addStat("Activity, Supernodes", m_groups.size() - m_inputPlanGroups);
        V3Stats::addStat("Activity, NBA supernodes", nbaGroups);
        V3Stats::addStat("Activity, Input-gated NBA functions", m_inputPlans);
        V3Stats::addStat("Activity, Input-gated NBA supernodes", inputGatedGroups);
        V3Stats::addStat("Activity, Input-gated NBA seed groups", inputSeedGroups);
        V3Stats::addStat("Activity, Input-gated NBA input bits", inputGatedBits);
        V3Stats::addStat("Activity, Input-gated NBA body instructions", inputGatedInstrs);
        V3Stats::addStat("Activity, MTask active predicates", m_activeMtasks);
        V3Stats::addStat("Activity, Non-compact MTask predicates", m_nonCompactMtasks);
        V3Stats::addStat("Activity, Compact NBA supernodes", m_compactNba ? m_groups.size() : 0);
        V3Stats::addStat("Activity, Generation registers", m_compactRegs);
        V3Stats::addStat("Activity, Seed supernodes", seedGroups);
        V3Stats::addStat("Activity, Register-gated supernodes", regGatedGroups);
        V3Stats::addStat("Activity, Tracked variables", m_shadowVscps.size());
        V3Stats::addStat("Activity, Register inputs", m_regBits.size());
        V3Stats::addStat("Activity, Change functions", changeFunctions);
    }

public:
    explicit ActivityInstrumenter(AstNetlist* netlistp)
        : m_netlistp{netlistp} {
        instrument();
    }
};

}  // namespace

void V3Activity::activityAll(AstNetlist* nodep) {
    if (v3Global.opt.optActivity()) {
        UINFO(2, __FUNCTION__ << ":");
        { ActivityInstrumenter{nodep}; }
        V3Global::dumpCheckGlobalTree("activity", 0, dumpTreeEitherLevel() >= 6);
    }
    // Later passes may inline these functions, so don't leave references dangling
    nodep->evalBodyFuncp(VEval::ACT, nullptr);
    nodep->evalBodyFuncp(VEval::NBA, nullptr);
    nodep->nbaExecGraphp(nullptr);
}
