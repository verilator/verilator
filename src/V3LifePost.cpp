// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: NBA shadow variable assignment elimination
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2003-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************
//
// Given a pair of variables 'd' and 'q', where 'd' is the shadow variable
// created by V3Delayed using the ShadowVar scheme. Attemp to turn this code:
//
//      ... reads of 'q' ok here
//  X1:  d = q; // First and complete write of 'd' (the pre-scheduled NBA initial assignment)
//      ... reads of 'q' ok here
//       d = foo; // Second assignment to 'd'
//      ... no reads of 'q' here
//  X2:  q = d; // Only and complete write of 'q', only read of 'd' (the post-scheduled NBA commit)
//      ... reads of 'q' ok here
//
// into:
//
//  X1:  q = q;
//       ...
//       q = foo;
//       ...
//  X2:  q = q;
//
// by replacing 'd' with 'q'. This then allows deletion of 'd' and the two assignments.
//
// More formally, with the non-sequential mtasks graph, we must prove all of these:
//  1) No reads of 'd' anywhere except for the ASSIGNPOST itself
//  2) No write of 'q' anywhere except for the ASSIGNPOST itself
//  3) The first write of 'd' is complete (writes all bits)
//  4) Every read  of 'q' either falls before the second write of 'd', or after only read of 'd'
//     (locations sharing an enclosing AstLoop are unordered, tracked via each location's
//     outermost enclosing AstLoop ID, so loop back-edges cannot place a read after a write)
//
// Notes:
//
// While these rules could be applied to any variables, not just the NBA
// shadow variables. **Proving** that no reads of 'q' happen after the second
// assignment of 'd' is difficult due to the presence of loops (the whole
// eval_nba is inside a loop), virtual methods and other dynamic executions.
// For the NBA shadow variables, we can compute this safely as their use
// is understood as we schedule their first and last assignments specially.
//
// Constraint 2 could be relaxed to "no write of 'q' before the only read of
// 'd', however we only have one write of 'q', created in V3Delayed, so
// trying harder would just be a code coverage hole today.
//
// Constraint 3 should always hold with V3Delayed, will check assert it.
//
// If old-value reads prevent elimination, constant partial writes can still narrow both
// copies to the words containing those writes. Other shadow bits are never read. The
// assignments keep their original positions, so evaluation order and scheduling are unchanged.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3LifePost.h"

#include "V3CallTargets.h"
#include "V3ExecGraph.h"
#include "V3GraphPathChecker.h"
#include "V3Stats.h"

#include <algorithm>
#include <memory>
#include <unordered_map>
#include <unordered_set>

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// LifePost delay elimination

class LifePostDlyVisitor final : public VNVisitorConst {
    // TYPES

    // Location of AstNode within the program
    template <typename T_Node>
    class Location final {
        template <typename U_Node>
        friend class Location;

        T_Node* m_nodep;  // The AstNode being recorded
        const AstExecGraph* m_egraphp;  // AstExecTraph location is under, if any
        const ExecMTask* m_mtaskp;  // The ExecMTask location is under, if any
        const uint32_t m_seqNum;  // Location counter
        const uint32_t m_loopId;  // Outermost enclosing AstLoop instance ID, or 0 if not in a loop

    public:
        Location(T_Node* nodep, const AstExecGraph* egp, const ExecMTask* mtaskp, uint32_t seqNum,
                 uint32_t loopId)
            : m_nodep{nodep}
            , m_egraphp{egp}
            , m_mtaskp{mtaskp}
            , m_seqNum{seqNum}
            , m_loopId{loopId} {}
        Location() = delete;

        T_Node* const& nodep() const { return m_nodep; }

        // "is before" - Every execution of 'this' strictly precedes every execution of 'that'.
        // Incomparability is possible if they are in independent mtasks or share an enclosing
        // loop (where a back-edge may run a later iteration of 'this' after 'that').
        template <typename U_Node>
        bool operator<(const Location<U_Node>& that) const {
            if (m_loopId && m_loopId == that.m_loopId) return false;
            // If they are in different mtasks under the same graph, check for a path in the graph
            if (m_egraphp && m_egraphp == that.m_egraphp && m_mtaskp != that.m_mtaskp) {
                GraphPathChecker* const checkerp = m_egraphp->user1u().to<GraphPathChecker*>();
                return checkerp->pathExistsFrom(m_mtaskp, that.m_mtaskp);
            }
            // Otherwise the sequence numbers work (one/both outside graph, or both in same mtask)
            return m_seqNum < that.m_seqNum;
        }
    };

    // NODE STATE
    // AstVarScope::user1()    -> bool: referenced outside _eval__nba
    // AstVarScope::user4p()   -> AstVarScope*: Replacement variable
    // AstExecGraph::user1p()  -> GraphPathChecker*: path checker for this AstExecGraph
    const VNUser1InUse m_inuser1;
    const VNUser4InUse m_inuser4;

    // STATE
    uint32_t m_sequence = 0;  // Sequence number of assigns/varrefs,
    uint32_t m_loopId = 0;  // Outermost enclosing AstLoop instance ID, or 0 if outside loops
    uint32_t m_nextLoopId = 0;  // Next unique ID for an outermost AstLoop entry
    const AstExecGraph* m_execGraphp = nullptr;  // Current AstExecGraph being processed (or null)
    const ExecMTask* m_execMTaskp = nullptr;  // Current ExecMTask being processed (or null)
    VDouble0 m_statAssnDel;  // Statistic tracking
    VDouble0 m_statWordsSaved;  // Words removed from NBA shadow copies
    // Maps from Varscope to all their reads and writes
    using LocMap = std::unordered_map<const AstVarScope*, std::vector<Location<AstVarRef>>>;
    LocMap m_reads;  // VarScope read locations
    LocMap m_writes;  // VarScope write locations
    std::vector<Location<AstNodeAssign>> m_assigns;  // Assignments considered for removal
    std::vector<std::unique_ptr<GraphPathChecker>> m_checkers;  // Storage for exec graph checkers
    const AstCFunc* const m_nbaFuncp;  // The 'nba' region entry point
    bool m_inEvalNba = false;  // Traversing under the 'nba' region entry point
    // The functions a call may run, also through a virtual call
    const std::unique_ptr<V3CallTargets> m_callTargetsp = V3CallTargets::build();
    std::vector<AstCFunc*> m_dpiExportImplps;  // DPI export implementations

    // Cached summary of optimizeLifePost() VarScopes read/written transitively by a callee
    struct CalleeAccess final {
        std::vector<AstVarRef*> readRefps;  // One ref per VarScope read
        std::vector<AstVarRef*> writeRefps;  // One ref per VarScope written
    };
    struct PendingDirect final {
        std::vector<AstVarRef*> readRefps;
        std::vector<AstVarRef*> writeRefps;
        std::vector<std::shared_ptr<CalleeAccess>> doneSummaries;
    };
    std::unordered_map<AstCFunc*, std::shared_ptr<CalleeAccess>> m_calleeCache;
    std::unordered_map<AstCFunc*, uint32_t> m_tarjanIndex;
    std::unordered_map<AstCFunc*, uint32_t> m_tarjanLow;
    std::unordered_map<AstCFunc*, PendingDirect> m_pendingDirect;
    std::vector<AstCFunc*> m_tarjanStack;
    std::unordered_set<AstCFunc*> m_onTarjanStack;
    uint32_t m_nextTarjanIndex = 1;
    std::shared_ptr<CalleeAccess> m_dpiExportsSummaryp;

    // Collect direct optimizeLifePost() variable accesses and direct callees of one function
    class DirectCalleeVisitor final : public VNVisitorConst {
        const V3CallTargets& m_callTargets;
        const std::vector<AstCFunc*>& m_dpiExportImplps;
        std::vector<AstVarRef*>& m_readRefps;
        std::vector<AstVarRef*>& m_writeRefps;
        std::vector<AstCFunc*>& m_calleeps;

        void visit(AstVarRef* nodep) override {
            if (!nodep->varScopep()->optimizeLifePost()) return;
            if (nodep->access().isReadOrRW()) m_readRefps.push_back(nodep);
            if (nodep->access().isWriteOrRW()) m_writeRefps.push_back(nodep);
        }
        void visit(AstNodeCCall* nodep) override {
            iterateChildrenConst(nodep);
            AstCFunc* const funcp = nodep->funcp();
            if (funcp->dpiImportWrapper()) {
                if (funcp->dpiContext()) {
                    m_calleeps.insert(m_calleeps.end(), m_dpiExportImplps.begin(),
                                      m_dpiExportImplps.end());
                }
                return;
            }
            const std::vector<AstCFunc*>& targetps = m_callTargets.getTargets(nodep);
            m_calleeps.insert(m_calleeps.end(), targetps.begin(), targetps.end());
        }
        void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

    public:
        DirectCalleeVisitor(AstCFunc* funcp, const V3CallTargets& callTargets,
                            const std::vector<AstCFunc*>& dpiExportImplps,
                            std::vector<AstVarRef*>& readRefps,
                            std::vector<AstVarRef*>& writeRefps, std::vector<AstCFunc*>& calleeps)
            : m_callTargets{callTargets}
            , m_dpiExportImplps{dpiExportImplps}
            , m_readRefps{readRefps}
            , m_writeRefps{writeRefps}
            , m_calleeps{calleeps} {
            iterateChildrenConst(funcp);
        }
    };

    // METHODS
    void narrowCopies(AstNodeAssign* postp, AstVarScope* dVscp,
                      const std::vector<Location<AstVarRef>>& writes) {
        if (!dVscp->isWide()) return;
        AstNodeAssign* const prep = VN_AS(writes[0].nodep()->backp(), NodeAssign);
        UASSERT_OBJ(VN_AS(prep->lhsp(), VarRef)->varScopep()
                            == VN_AS(postp->rhsp(), VarRef)->varScopep()
                        && VN_AS(prep->rhsp(), VarRef)->varScopep()
                               == VN_AS(postp->lhsp(), VarRef)->varScopep(),
                    prep, "NBA shadow pre/post assignments are not reverse copies");

        int lsb = dVscp->width();
        int end = 0;
        for (size_t i = 1; i < writes.size(); ++i) {
            const AstSel* const selp = VN_CAST(writes[i].nodep()->backp(), Sel);
            if (!selp || !VN_IS(selp->lsbp(), Const)) return;
            const int start = selp->lsbConst();
            if (start > dVscp->width() - selp->width()) return;
            lsb = std::min(lsb, start);
            end = std::max(end, start + selp->width());
        }
        // Copy one word-aligned range enclosing all writes, including any gaps.
        lsb = VL_BITWORD_E(lsb) * VL_EDATASIZE;
        end = std::min(VL_WORDS_I(end) * VL_EDATASIZE, dVscp->width());
        const int width = end - lsb;
        if (width == dVscp->width()) return;
        for (AstNodeAssign* const assignp : {prep, postp}) {
            FileLine* const flp = assignp->fileline();
            assignp->lhsp(new AstSel{flp, assignp->lhsp()->unlinkFrBack(), lsb, width});
            assignp->rhsp(new AstSel{flp, assignp->rhsp()->unlinkFrBack(), lsb, width});
            assignp->dtypeFrom(assignp->lhsp());
        }
        m_statWordsSaved += 2 * (dVscp->widthWords() - VL_WORDS_I(width));
    }

    void squashAssignposts() {
        for (const Location<AstNodeAssign>& assign : m_assigns) {
            AstVarScope* const dVscp = VN_AS(assign.nodep()->rhsp(), VarRef)->varScopep();
            AstVarScope* const qVscp = VN_AS(assign.nodep()->lhsp(), VarRef)->varScopep();

            // We are considering deleting 'y', don't do it if referenced external to _eval__nba
            if (dVscp->user1()) continue;

            const std::vector<Location<AstVarRef>>& dWrites = m_writes[dVscp];
            UASSERT_OBJ(!dWrites.empty(), dVscp, "NBA shadow variable read but never written");

            // *** See file header for requirements ***

            // Proof (1) - Only read is on the RHS of this assignment
            if (m_reads[dVscp].size() > 1) continue;

            // Proof (2) - Only write is on the LHS of this assignment
            if (m_writes[qVscp].size() > 1) continue;

            // Proof (3) - Should always hold
            UASSERT_OBJ(VN_IS(dWrites.at(0).nodep()->backp(), NodeAssign), dVscp,
                        "Partial first write to NBA shadow variable");

            // Proof (4)
            if (dWrites.size() > 1) {
                // V3Order always serializes writes so they cannot be concurrent
                UASSERT_OBJ(dWrites[0] < dWrites[1], dVscp, "Concurrent writes");
                const bool qRdOK = [&]() {
                    for (const Location<AstVarRef>& qRead : m_reads[qVscp]) {
                        if (assign < qRead) continue;
                        // Check from 2nd write of 'd'
                        for (size_t i = 1; i < dWrites.size(); ++i) {
                            if (qRead < dWrites[i]) continue;
                            return false;
                        }
                    }
                    return true;
                }();
                if (!qRdOK) {
                    narrowCopies(assign.nodep(), dVscp, dWrites);
                    continue;
                }
            }

            // Mark variable for replacement
            dVscp->user4p(qVscp);
            // Delete assignment
            UINFO(4, "    DELETE " << assign.nodep());
            VL_DO_DANGLING(assign.nodep()->unlinkFrBack()->deleteTree(), assign.nodep());
            ++m_statAssnDel;
        }
    }

    // Trace code in the given function
    void trace(AstCFunc* nodep) {
        VL_RESTORER(m_inEvalNba);
        if (nodep == m_nbaFuncp) m_inEvalNba = true;
        iterateChildrenConst(nodep);
    }

    // Compute and cache transitive optimizeLifePost() reads/writes per callee using Tarjan SCCs
    // so mutual recursion gets exact unions and each callee AST is walked at most once.
    void computeCalleeScc(AstCFunc* funcp) {
        const uint32_t myIdx = m_nextTarjanIndex++;
        m_tarjanIndex[funcp] = myIdx;
        m_tarjanLow[funcp] = myIdx;
        m_tarjanStack.push_back(funcp);
        m_onTarjanStack.insert(funcp);

        PendingDirect local;
        std::vector<AstCFunc*> directCalleeps;
        DirectCalleeVisitor{funcp,           *m_callTargetsp,  m_dpiExportImplps,
                            local.readRefps, local.writeRefps, directCalleeps};

        for (AstCFunc* const calleep : directCalleeps) {
            const auto cacheIt = m_calleeCache.find(calleep);
            if (cacheIt != m_calleeCache.end()) {
                local.doneSummaries.push_back(cacheIt->second);
                continue;
            }
            if (!m_tarjanIndex.count(calleep)) {
                computeCalleeScc(calleep);
                m_tarjanLow[funcp] = std::min(m_tarjanLow[funcp], m_tarjanLow[calleep]);
                const auto doneIt = m_calleeCache.find(calleep);
                if (doneIt != m_calleeCache.end()) local.doneSummaries.push_back(doneIt->second);
            } else if (m_onTarjanStack.count(calleep)) {
                m_tarjanLow[funcp] = std::min(m_tarjanLow[funcp], m_tarjanIndex[calleep]);
            }
        }

        if (m_tarjanLow[funcp] != myIdx) {
            m_pendingDirect.emplace(funcp, std::move(local));
            return;
        }

        // Pop the completed SCC and build one shared deduplicated summary for all its members
        std::vector<AstCFunc*> sccMembers;
        while (true) {
            AstCFunc* const memberp = m_tarjanStack.back();
            m_tarjanStack.pop_back();
            m_onTarjanStack.erase(memberp);
            sccMembers.push_back(memberp);
            if (memberp == funcp) break;
        }

        const std::shared_ptr<CalleeAccess> summaryp = std::make_shared<CalleeAccess>();
        std::unordered_set<const AstVarScope*> seenReads;
        std::unordered_set<const AstVarScope*> seenWrites;
        const auto addPending = [&](const PendingDirect& p) {
            for (AstVarRef* const refp : p.readRefps) {
                if (seenReads.insert(refp->varScopep()).second)
                    summaryp->readRefps.push_back(refp);
            }
            for (AstVarRef* const refp : p.writeRefps) {
                if (seenWrites.insert(refp->varScopep()).second) {
                    summaryp->writeRefps.push_back(refp);
                }
            }
            for (const std::shared_ptr<CalleeAccess>& subp : p.doneSummaries) {
                for (AstVarRef* const refp : subp->readRefps) {
                    if (seenReads.insert(refp->varScopep()).second) {
                        summaryp->readRefps.push_back(refp);
                    }
                }
                for (AstVarRef* const refp : subp->writeRefps) {
                    if (seenWrites.insert(refp->varScopep()).second) {
                        summaryp->writeRefps.push_back(refp);
                    }
                }
            }
        };

        addPending(local);
        for (AstCFunc* const memberp : sccMembers) {
            if (memberp != funcp) {
                const auto pendIt = m_pendingDirect.find(memberp);
                if (pendIt != m_pendingDirect.end()) {
                    addPending(pendIt->second);
                    m_pendingDirect.erase(pendIt);
                }
            }
            m_calleeCache[memberp] = summaryp;
        }
    }

    const CalleeAccess& getCalleeSummary(AstCFunc* funcp) {
        const auto it = m_calleeCache.find(funcp);
        if (it != m_calleeCache.end()) return *it->second;
        computeCalleeScc(funcp);
        return *m_calleeCache.at(funcp);
    }

    const CalleeAccess& getDpiExportsSummary() {
        if (!m_dpiExportsSummaryp) {
            m_dpiExportsSummaryp = std::make_shared<CalleeAccess>();
            std::unordered_set<const AstVarScope*> seenReads;
            std::unordered_set<const AstVarScope*> seenWrites;
            for (AstCFunc* const exportp : m_dpiExportImplps) {
                const CalleeAccess& sub = getCalleeSummary(exportp);
                for (AstVarRef* const refp : sub.readRefps) {
                    if (seenReads.insert(refp->varScopep()).second) {
                        m_dpiExportsSummaryp->readRefps.push_back(refp);
                    }
                }
                for (AstVarRef* const refp : sub.writeRefps) {
                    if (seenWrites.insert(refp->varScopep()).second) {
                        m_dpiExportsSummaryp->writeRefps.push_back(refp);
                    }
                }
            }
        }
        return *m_dpiExportsSummaryp;
    }

    void recordCalleeAccess(const CalleeAccess& access) {
        if (access.readRefps.empty() && access.writeRefps.empty()) return;
        ++m_sequence;
        for (AstVarRef* const refp : access.readRefps) {
            m_reads[refp->varScopep()].emplace_back(refp, m_execGraphp, m_execMTaskp, m_sequence,
                                                    m_loopId);
        }
        for (AstVarRef* const refp : access.writeRefps) {
            m_writes[refp->varScopep()].emplace_back(refp, m_execGraphp, m_execMTaskp, m_sequence,
                                                     m_loopId);
        }
    }

    void recordCalleesAccess(const std::vector<AstCFunc*>& funcps) {
        if (funcps.empty()) return;
        if (funcps.size() == 1) {
            recordCalleeAccess(getCalleeSummary(funcps[0]));
            return;
        }
        std::unordered_set<const AstVarScope*> seenReads;
        std::unordered_set<const AstVarScope*> seenWrites;
        bool bumped = false;
        const auto bumpSeq = [&]() {
            if (!bumped) {
                ++m_sequence;
                bumped = true;
            }
        };
        for (AstCFunc* const funcp : funcps) {
            const CalleeAccess& access = getCalleeSummary(funcp);
            for (AstVarRef* const refp : access.readRefps) {
                if (seenReads.insert(refp->varScopep()).second) {
                    bumpSeq();
                    m_reads[refp->varScopep()].emplace_back(refp, m_execGraphp, m_execMTaskp,
                                                            m_sequence, m_loopId);
                }
            }
            for (AstVarRef* const refp : access.writeRefps) {
                if (seenWrites.insert(refp->varScopep()).second) {
                    bumpSeq();
                    m_writes[refp->varScopep()].emplace_back(refp, m_execGraphp, m_execMTaskp,
                                                             m_sequence, m_loopId);
                }
            }
        }
    }

    // VISITORS
    void visit(AstNetlist* nodep) override {
        // Collect DPI export implementations from all scopes without scanning all expressions
        const auto collectExports = [this](const AstScope* scopep) {
            if (!scopep) return;
            for (AstNode* blockp = scopep->blocksp(); blockp; blockp = blockp->nextp()) {
                AstCFunc* const funcp = VN_CAST(blockp, CFunc);
                if (funcp && funcp->dpiExportImpl()) m_dpiExportImplps.push_back(funcp);
            }
        };
        if (const AstTopScope* const topScopep = nodep->topScopep()) {
            collectExports(topScopep->scopep());
        }
        for (AstNodeModule* modp = nodep->modulesp(); modp;
             modp = VN_AS(modp->nextp(), NodeModule)) {
            for (AstNode* stmtp = modp->stmtsp(); stmtp; stmtp = stmtp->nextp()) {
                collectExports(VN_CAST(stmtp, Scope));
            }
        }
        // First, build maps of every location (mtask and sequence
        // within the mtask) where each varscope is read, and written.
        iterateChildrenConst(nodep);

        // We need to be able to pick up the first write of each variable.
        // V3Order serializes all writes, and we trace AstExecGraph in
        // dependency order, so the first one we encounter during tracing should
        // always be the one. It's somewhat expensive to assert so only with debugCheck().
        if (v3Global.opt.debugCheck()) {
            for (auto& pair : m_writes) {
                const std::vector<Location<AstVarRef>>& writes = pair.second;
                const Location<AstVarRef>& first = writes[0];
                for (size_t i = 1; i < writes.size(); ++i) {
                    UASSERT_OBJ(first < writes[i], pair.first, "First write is not the first");
                }
            }
        }

        // Find all assignposts. Determine which ones can be
        // eliminated. Remove those, and mark their dly vars' user4 field
        // to indicate we should replace these dly vars with their original
        // variables.
        squashAssignposts();

        // Apply replacements
        nodep->foreach([](AstVarRef* nodep) {
            const AstVarScope* const vscp = nodep->varScopep();
            AstVarScope* const replacementp = VN_AS(vscp->user4p(), VarScope);
            if (!replacementp) return;
            UINFO(9, "  Replace " << nodep << " target " << vscp << " with " << replacementp);
            nodep->varScopep(replacementp);
            nodep->varp(replacementp->varp());
        });
    }

    void visit(AstVarRef* nodep) override {
        // We only try to optimize NBA shadow variables
        if (!nodep->varScopep()->optimizeLifePost()) return;

        // Mark variables referenced outside the 'nba' region
        if (!m_inEvalNba) {
            nodep->varScopep()->user1(true);
            return;
        }

        // Consumption/generation of a variable,
        const AstVarScope* const vscp = nodep->varScopep();
        UASSERT_OBJ(vscp, nodep, "Scope not assigned");

        ++m_sequence;
        if (nodep->access().isWriteOrRW()) {
            m_writes[vscp].emplace_back(nodep, m_execGraphp, m_execMTaskp, m_sequence, m_loopId);
        }
        if (nodep->access().isReadOrRW()) {
            m_reads[vscp].emplace_back(nodep, m_execGraphp, m_execMTaskp, m_sequence, m_loopId);
        }
    }
    void visit(AstLoop* nodep) override {
        VL_RESTORER(m_loopId);
        if (!m_loopId) m_loopId = ++m_nextLoopId;
        iterateChildrenConst(nodep);
    }
    void visit(AstNodeAssign* nodep) override {
        // Record RHS before assignment
        iterateConst(nodep->rhsp());
        // If a straight assignment between NBA variables, consider for removal
        if (const AstVarRef* const lhsp = VN_CAST(nodep->lhsp(), VarRef)) {
            if (const AstVarRef* const rhsp = VN_CAST(nodep->rhsp(), VarRef)) {
                if (lhsp->varScopep()->optimizeLifePost()  //
                    && rhsp->varScopep()->optimizeLifePost()) {
                    m_assigns.emplace_back(nodep, m_execGraphp, m_execMTaskp, ++m_sequence,
                                           m_loopId);
                }
            }
        }
        // Record LHS after assignment
        iterateConst(nodep->lhsp());
    }
    void visit(AstNodeCCall* nodep) override {
        iterateChildrenConst(nodep);
        AstCFunc* const funcp = nodep->funcp();
        if (!m_inEvalNba) {
            // Entry points are roots of the trace, no need to do it here
            if (funcp->entryPoint()) return;
            trace(funcp);
            return;
        }
        if (funcp->dpiImportWrapper()) {
            if (funcp->dpiContext()) recordCalleeAccess(getDpiExportsSummary());
            return;
        }
        if (!funcp->entryPoint()) {
            trace(funcp);
            return;
        }
        recordCalleesAccess(m_callTargetsp->getTargets(nodep));
    }
    void visit(AstExecGraph* nodep) override {
        UASSERT_OBJ(!m_execGraphp, nodep, "Nested AstExecGraph");
        VL_RESTORER(m_execGraphp);
        m_execGraphp = nodep;

        // Set up the path checker for this graph
        UASSERT_OBJ(!nodep->user1p(), nodep, "AstExecGraph visited twice");
        m_checkers.emplace_back(new GraphPathChecker{nodep->depGraphp()});
        nodep->user1p(m_checkers.back().get());

        // Trace each mtask body. Note: the vertices are in topological order,
        // and we do not reset m_sequence, so a lower sequence number does
        // guarantee a node is not earlier than a higher sequence number, but
        // might still be concurrent.
        for (V3GraphVertex& mtaskVtx : nodep->depGraphp()->vertices()) {
            const ExecMTask* const mtaskp = mtaskVtx.as<ExecMTask>();
            VL_RESTORER(m_execMTaskp);
            m_execMTaskp = mtaskp;
            trace(mtaskp->funcp());
        }
    }
    void visit(AstCFunc* nodep) override {
        // Start a trace from each entry point
        if (nodep->entryPoint()) trace(nodep);
    }
    //-----
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    // CONSTRUCTORS
    explicit LifePostDlyVisitor(AstNetlist* netlistp)
        : m_nbaFuncp{netlistp->evalFuncp(VEval::NBA)} {
        iterateConst(netlistp);
    }
    ~LifePostDlyVisitor() override {
        V3Stats::addStat("Optimizations, Lifetime postassign deletions", m_statAssnDel);
        V3Stats::addStat("Optimizations, Lifetime NBA copy words removed", m_statWordsSaved);
    }
};

//######################################################################
// LifePost class functions

void V3LifePost::lifepostAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    { LifePostDlyVisitor{nodep}; }  // Destruct before checking
    V3Global::dumpCheckGlobalTree("life_post", 0, dumpTreeEitherLevel() >= 3);
}
