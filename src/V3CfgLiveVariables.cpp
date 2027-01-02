// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: CFG liveness analysis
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
//
// Classical data flow analysis computing live variables input to a CFG
// https://en.wikipedia.org/wiki/Live-variable_analysis
//
// Liveness is computed for each grain of a variable (see AstNodeDType::grains()).
// A read makes live the grains of its longest static prefix (see V3StaticPrefix).
// An assignment kills only the grains it writes exactly.
//
//*************************************************************************

#include "config_build.h"
#include "verilatedos.h"

#include "V3Ast.h"
#include "V3Cfg.h"
#include "V3StaticPrefix.h"

#include <algorithm>
#include <unordered_map>
#include <utility>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// The liveness analysis

class CfgLiveVariables final : VNVisitorConst {
    // TYPES
    // Grains of some variables (see AstNodeDType::grains())
    using VarGrains = std::unordered_map<AstVarScope*, VIntervalSet<uint64_t>>;

    // State associted with each basic block
    struct BlockState final {
        VarGrains m_gen;  // Grains read in the block before being assigned in it
        VarGrains m_kill;  // Grains assigned whenever the block executes
        VarGrains m_liveIn;  // Grains live on entry to the block
        VarGrains m_liveOut;  // Grains live on exit from the block
    };

    // STATE
    const CfgGraph& m_cfg;  // The CFG beign analysed
    const V3Cfg::CallEffectsMap* const m_callEffectsp;  // Optional callee summaries
    const bool m_skipFuncLocals;  // Ignore function-local variables when analyzing callees
    // State for each block
    CfgBlockMap<BlockState> m_blockState{m_cfg.makeBlockMap<BlockState>()};
    BlockState* m_currp = nullptr;  // State of current block being analysed

    // METHODS

    // Grains live on entry to the CFG
    const VarGrains& liveIn() const { return m_blockState[m_cfg.enter()].m_liveIn; }

    // Add the grains of the variable to 'live', except those in 'kill'
    static void addNotKilled(VarGrains& live, AstVarScope* vscp,
                             const VIntervalSet<uint64_t>& grains, const VarGrains& kill) {
        const auto it = kill.find(vscp);
        if (it == kill.end()) {
            live[vscp].add(grains);
        } else {
            const VIntervalSet<uint64_t> notKilled = grains.minus(it->second);
            if (!notKilled.empty()) live[vscp].add(notKilled);
        }
    }

    // Read grains are live, unless assigned earlier in the block
    void read(AstVarScope* vscp, const VIntervalSet<uint64_t>& grains) {
        if (grains.empty()) return;
        if (m_skipFuncLocals && vscp->varp()->isFuncLocal()) return;
        addNotKilled(m_currp->m_gen, vscp, grains, m_currp->m_kill);
    }

    // Account for reads from summarized callees under the given node
    void callReads(AstNode* nodep) {
        if (!m_callEffectsp) return;
        nodep->foreach([&](const AstNodeCCall* callp) {
            const auto it = m_callEffectsp->find(callp->funcp());
            if (it == m_callEffectsp->end() || !it->second.m_gen) return;
            for (const auto& pair : *it->second.m_gen) read(pair.first, pair.second);
        });
    }

    // Account for the reads under the given node
    void references(AstNode* nodep) {
        const V3StaticPrefix prefixes{nodep};
        for (const auto& pair : prefixes.varRefs()) {
            AstVarScope* const vscp = pair.first;
            read(vscp, pair.second.m_mayRd);
            read(vscp, pair.second.m_mayRw);
        }
        callReads(nodep);
    }

    // Kill the grains the given assignment target definitely writes
    void assigned(AstNodeExpr* lhsp) {
        const V3StaticPrefix prefixes{lhsp};
        for (const auto& pair : prefixes.varRefs()) {
            if (pair.second.m_defWr.empty()) continue;
            // Writes of these do not count
            if (pair.first->varp()->ignoreSchedWrite()) continue;
            if (m_skipFuncLocals && pair.first->varp()->isFuncLocal()) continue;
            m_currp->m_kill[pair.first].add(pair.second.m_defWr);
        }
    }

    // Kill what the given call definitely assigns
    void called(AstNodeExpr* exprp) {
        // Output arguments are assigned on return (IEEE 1800-2023 13.5.1)
        if (AstNodeCCall* const callp = VN_CAST(exprp, NodeCCall)) {
            if (m_callEffectsp) {
                const auto it = m_callEffectsp->find(callp->funcp());
                if (it != m_callEffectsp->end() && it->second.m_kill) {
                    for (const auto& pair : *it->second.m_kill) {
                        if (m_skipFuncLocals && pair.first->varp()->isFuncLocal()) continue;
                        m_currp->m_kill[pair.first].add(pair.second);
                    }
                }
            }
            for (AstNodeExpr* const argp : callp->argspList()) {
                // Writes nested in other arguments might be conditional
                if (VN_IS(argp, VarRef)) assigned(argp);
            }
            return;
        }
        // Methods replacing the whole container
        if (AstCMethodHard* const methodp = VN_CAST(exprp, CMethodHard)) {
            switch (methodp->method()) {
            case VCMethod::ASSOC_CLEAR:
            case VCMethod::DYN_CLEAR:
            case VCMethod::DYN_RENEW:
            case VCMethod::DYN_RENEW_COPY: assigned(methodp->fromp()); break;
            default: break;
            }
        }
    }

    // Apply transfer function of block, return true if changed
    bool transfer(const CfgBlock& bb) {
        BlockState& state = m_blockState[bb];

        // liveIn = gen union (liveOut - kill)
        VarGrains liveIn = state.m_gen;
        for (const auto& pair : state.m_liveOut) {
            addNotKilled(liveIn, pair.first, pair.second, state.m_kill);
        }
        if (liveIn == state.m_liveIn) return false;
        std::swap(liveIn, state.m_liveIn);
        return true;
    }

    // VISIT

    // Only statements are visited
    void visit(AstNode* nodep) override {  // LCOV_EXCL_START
        nodep->v3fatalSrc("Non-statement node in CFG liveness: " << nodep->typeName());
    }  // LCOV_EXCL_STOP

    // Every statement in a basic block is handled explicitly below
    void visit(AstNodeStmt* nodep) override {  // LCOV_EXCL_START
        nodep->v3fatalSrc("Unhandled statement in CFG liveness: " << nodep->typeName());
    }  // LCOV_EXCL_STOP

    // Assignments, reading before writing
    void visit(AstAssign* nodep) override {
        references(nodep);
        assigned(nodep->lhsp());
    }
    void visit(AstAssignW* nodep) override {
        references(nodep);
        assigned(nodep->lhsp());
    }
    void visit(AstSFormat* nodep) override {
        references(nodep);
        assigned(nodep->lhsp());
    }

    // Calls, reading before assigning the outputs
    void visit(AstCAwait* nodep) override {
        references(nodep);
        called(nodep->exprp());
    }
    void visit(AstStmtExpr* nodep) override {
        references(nodep);
        called(nodep->exprp());
    }

    // Statements reading everything they reference, and definitely writing nothing
    void visit(AstCStmt* nodep) override { references(nodep); }
    void visit(AstCStmtUser* nodep) override { references(nodep); }
    void visit(AstCoverInc* nodep) override { references(nodep); }
    void visit(AstDisableFork* nodep) override { references(nodep); }
    void visit(AstDisplay* nodep) override { references(nodep); }
    void visit(AstDumpCtl* nodep) override { references(nodep); }
    void visit(AstFClose* nodep) override { references(nodep); }
    void visit(AstFFlush* nodep) override { references(nodep); }
    void visit(AstFinish* nodep) override { references(nodep); }
    void visit(AstFireEvent* nodep) override { references(nodep); }
    void visit(AstNodeReadWriteMem* nodep) override { references(nodep); }
    void visit(AstPrintTimeScale* nodep) override { references(nodep); }
    void visit(AstStackTraceT* nodep) override { references(nodep); }
    void visit(AstStop* nodep) override { references(nodep); }
    void visit(AstSystemT* nodep) override { references(nodep); }
    void visit(AstTimeFormat* nodep) override { references(nodep); }
    void visit(AstNbaEnqueue* nodep) override { references(nodep); }
    void visit(AstWaitFork* nodep) override { references(nodep); }

    // Forked processes start once this process blocks (IEEE 1800-2023 9.3.2), so they assign
    // nothing definitely. Their reads count as reads here, as for @* (IEEE 1800-2023 9.4.2.2).
    // Their local variables do not exist outside them.
    void visit(AstFork* nodep) override {
        const V3StaticPrefix prefixes{nodep};
        for (const auto& pair : prefixes.varRefs()) {
            AstVarScope* const vscp = pair.first;
            if (vscp->varp()->isFuncLocal()) continue;
            read(vscp, pair.second.m_mayRd);
            read(vscp, pair.second.m_mayRw);
        }
        callReads(nodep);
    }

    // Only the condition check belongs to the terminated basic block
    void visit(AstIf* nodep) override { references(nodep->condp()); }
    void visit(AstLoopTest* nodep) override { references(nodep->condp()); }

    // Only the timing control belongs to the basic block, the statements under it follow it
    void visit(AstDelay* nodep) override {
        references(nodep->lhsp());
        references(nodep->rhsp());
        references(nodep->throughoutp());
    }
    void visit(AstEventControl* nodep) override {
        references(nodep->sentreep());
        references(nodep->countp());
    }
    void visit(AstWait* nodep) override { references(nodep->condp()); }

    // CONSTRUCTOR
    CfgLiveVariables(const CfgGraph& cfg, const VarGrains& liveOut,
                     const V3Cfg::CallEffectsMap* callEffectsp, bool skipFuncLocals)
        : m_cfg{cfg}
        , m_callEffectsp{callEffectsp}
        , m_skipFuncLocals{skipFuncLocals} {
        m_blockState[cfg.exit()].m_liveOut = liveOut;
        // For each basic block, compute the gen and kill set via visit
        for (const V3GraphVertex& vtx : cfg.vertices()) {
            const CfgBlock& bb = static_cast<const CfgBlock&>(vtx);
            VL_RESTORER(m_currp);
            m_currp = &m_blockState[bb];
            for (AstNode* const stmtp : bb.stmtps()) iterateConst(stmtp);
        }

        // Perform the flow analysis. Blocks are stored in reverse post-order, so visiting them
        // backwards computes each block after its successors, unless there is a loop, in which
        // case repeat until nothing changes.
        const bool containsLoop = cfg.containsLoop();
        for (bool changed = true; changed;) {
            changed = false;
            for (const V3GraphVertex& vtx : vlstd::reverse_view(cfg.vertices())) {
                const CfgBlock& bb = static_cast<const CfgBlock&>(vtx);
                BlockState& state = m_blockState[bb];
                // Compute meet (liveOut = union liveIn of successors)
                bb.forEachSuccessor([&](const CfgBlock& succ) {
                    for (const auto& pair : m_blockState[succ].m_liveIn) {
                        state.m_liveOut[pair.first].add(pair.second);
                    }
                });
                // Apply transfer function of block
                if (transfer(bb)) changed = true;
            }
            if (!containsLoop) break;
        }
    }

public:
    static std::vector<std::pair<AstVarScope*, VIntervalSet<uint64_t>>>
    apply(const CfgGraph& cfg, const VarGrains& liveOut,
          const V3Cfg::CallEffectsMap* callEffectsp, bool skipFuncLocals) {
        CfgLiveVariables analysis{cfg, liveOut, callEffectsp, skipFuncLocals};
        // Gather variables live in to the entry block
        const VarGrains& lin = analysis.liveIn();
        std::vector<std::pair<AstVarScope*, VIntervalSet<uint64_t>>> result{lin.begin(),
                                                                            lin.end()};
        // Sort for stability
        std::stable_sort(result.begin(), result.end(), [](const auto& a, const auto& b) {  //
            return a.first->name() < b.first->name();
        });
        return result;
    }
};

std::vector<std::pair<AstVarScope*, VIntervalSet<uint64_t>>>
V3Cfg::liveVarScopes(const CfgGraph& cfg,
                     const std::unordered_map<AstVarScope*, VIntervalSet<uint64_t>>& liveOut,
                     const CallEffectsMap* callEffectsp, bool skipFuncLocals) {
    return CfgLiveVariables::apply(cfg, liveOut, callEffectsp, skipFuncLocals);
}
