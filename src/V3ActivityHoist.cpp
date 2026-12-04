// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Hoist clocked computation out of NBA commits
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// This pass splits eligible clocked always blocks into a computation block and
// a register commit block, so that V3Activity can gate the computation.
//
// Eligibility:
// - The process is an ALWAYS or ALWAYS_FF under a clocked AstActive.
// - Every statement is an assignment whose left-hand side is a simple VarRef
//   to a tracked (2-state, integral, non-externally-visible) variable.
// - Conditions and right-hand sides are pure, do not call user code, and only
//   read tracked variables. Trigger variables may be read in conditions, but
//   not in right-hand sides.
// - All writes to a target in the design are in this block.
// - A target assigned with a blocking assignment may only be read in a later
//   statement of the same branch.
//
// Transformation:
// - Blocking assignments and right-hand-side computation move into a new
//   clocked always block marked with activityNext(). V3Sched places that block
//   in the ACT region.
// - Each nonblocking assignment stays in the NBA region to commit the register,
//   but its right-hand side is replaced by a read from a __VactNext__
//   temporary computed in the new ACT block.
// - Variables read outside the block are not hoisted, as moving the read would
//   lose the value from the previous clock edge.
//
// This pass runs before V3Delayed and V3Sched, while the clocked always blocks
// and their nonblocking assignments are still in their original form. V3Sched
// records the activityNext() marker on the emitted function, which V3Activity
// later uses to gate that function.
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2026-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3ActivityHoist.h"

#include "V3SharedTmps.h"
#include "V3Stats.h"

#include <algorithm>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

namespace {

using VscpSet = std::unordered_set<AstVarScope*>;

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

//######################################################################
// Activity hoist write visitor
//
// Records writes inside and outside clocked blocks.

class ActivityHoistWriteVisitor final : public VNVisitorConst {
    std::unordered_map<const AstVarScope*, uint32_t>&
        m_writeCounts;  // Write counts of candidate variables
    std::unordered_map<const AstVarScope*, uint32_t>&
        m_otherWrites;  // Write counts outside the candidate block
    bool m_inDly = false;  // True inside a delayed assignment
    bool m_inOnce = false;  // True inside an initial block

    void visit(AstInitial* nodep) override {
        VL_RESTORER(m_inOnce);
        m_inOnce = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstInitialStatic* nodep) override {
        VL_RESTORER(m_inOnce);
        m_inOnce = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstFinal* nodep) override {
        VL_RESTORER(m_inOnce);
        m_inOnce = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstAssignDly* nodep) override {
        VL_RESTORER(m_inDly);
        m_inDly = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstNodeAssign* nodep) override {
        VL_RESTORER(m_inDly);
        m_inDly = false;
        iterateChildrenConst(nodep);
    }
    void visit(AstVarRef* nodep) override {
        if (m_inOnce) return;
        if (nodep->access().isWriteOrRW()) {
            ++m_writeCounts[nodep->varScopep()];
            if (!m_inDly) ++m_otherWrites[nodep->varScopep()];
        }
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    ActivityHoistWriteVisitor(AstNode* nodep,
                              std::unordered_map<const AstVarScope*, uint32_t>& writeCounts,
                              std::unordered_map<const AstVarScope*, uint32_t>& otherWrites)
        : m_writeCounts{writeCounts}
        , m_otherWrites{otherWrites} {
        iterateConst(nodep);
    }
};

//######################################################################
// Activity hoist pure expression visitor
//
// Tests whether an expression is side-effect free and only reads tracked
// variables, optionally allowing reads of the trigger variables.

class ActivityHoistPureExprVisitor final : public VNVisitorConst {
    bool m_ok = true;  // True while the expression is pure
    const VscpSet& m_triggers;  // Trigger variables
    const bool m_allowTriggerReads;  // True when reading triggers is allowed

    void visit(AstVarRef* nodep) override {
        if (!nodep->access().isReadOnly()) m_ok = false;
        if (!m_allowTriggerReads && m_triggers.count(nodep->varScopep())) m_ok = false;
        const AstBasicDType* const dtypep
            = VN_CAST(nodep->varScopep()->dtypep()->skipRefp(), BasicDType);
        if (!dtypep || !dtypep->isIntegralOrPacked() || dtypep->isFourstate()
            || dtypep->width() <= 0) {
            m_ok = false;
        }
    }
    void visit(AstNodeCCall* nodep) override { m_ok = false; }
    void visit(AstCMethodHard* nodep) override { m_ok = false; }
    void visit(AstCStmt* nodep) override { m_ok = false; }
    void visit(AstFuncRef* nodep) override { m_ok = false; }
    void visit(AstNode* nodep) override {
        if (!nodep->isPure()) {
            m_ok = false;
            return;
        }
        iterateChildrenConst(nodep);
    }

public:
    ActivityHoistPureExprVisitor(AstNode* nodep, const VscpSet& triggers, bool allowTriggerReads)
        : m_triggers{triggers}
        , m_allowTriggerReads{allowTriggerReads} {
        iterateConst(nodep);
    }
    bool ok() const { return m_ok; }
};

struct ExprRead final {
    AstVarScope* m_vscp = nullptr;  // Variable that was read
    std::vector<uint32_t> m_branches;  // Enclosing branch path
    bool m_cond = false;  // True when read in a condition
};

//######################################################################
// Activity hoist read visitor
//
// Records reads with their enclosing branch path.

class ActivityHoistReadVisitor final : public VNVisitorConst {
    std::vector<ExprRead>& m_reads;  // Collected reads
    const std::vector<uint32_t>& m_branches;  // Current branch path
    const bool m_cond;  // True while in a condition

    void visit(AstVarRef* nodep) override {
        if (nodep->access().isReadOrRW()) {
            m_reads.push_back(ExprRead{nodep->varScopep(), m_branches, m_cond});
        }
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    ActivityHoistReadVisitor(AstNode* nodep, std::vector<ExprRead>& reads,
                             const std::vector<uint32_t>& branches, bool cond)
        : m_reads{reads}
        , m_branches{branches}
        , m_cond{cond} {
        iterateConst(nodep);
    }
};

//######################################################################
// Activity hoist outside read visitor
//
// Records candidate variables that are read outside a single clocked block.

class ActivityHoistOutsideReadVisitor final : public VNVisitorConst {
    const std::unordered_map<const AstVarScope*, uint32_t>&
        m_writeCounts;  // Variables written in the design
    std::unordered_map<AstVarScope*, AstAlways*>&
        m_soleReader;  // The only block that reads each variable
    VscpSet& m_outsideReads;  // Read outside any block, or by multiple blocks
    AstAlways* m_alwaysp = nullptr;  // Block currently being scanned

    void visit(AstAlways* nodep) override {
        VL_RESTORER(m_alwaysp);
        m_alwaysp = nodep;
        iterateChildrenConst(nodep);
    }
    void visit(AstVarRef* nodep) override {
        if (!nodep->access().isReadOrRW()) return;
        AstVarScope* const vscp = nodep->varScopep();
        if (!m_writeCounts.count(vscp)) return;
        if (!m_alwaysp) {
            m_outsideReads.emplace(vscp);
            return;
        }
        const auto it = m_soleReader.find(vscp);
        if (it == m_soleReader.end()) {
            m_soleReader.emplace(vscp, m_alwaysp);
        } else if (it->second != m_alwaysp) {
            m_outsideReads.emplace(vscp);
            m_soleReader.erase(it);
        }
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    ActivityHoistOutsideReadVisitor(
        AstNetlist* netlistp, const std::unordered_map<const AstVarScope*, uint32_t>& writeCounts,
        std::unordered_map<AstVarScope*, AstAlways*>& soleReader, VscpSet& outsideReads)
        : m_writeCounts{writeCounts}
        , m_soleReader{soleReader}
        , m_outsideReads{outsideReads} {
        iterateConst(netlistp);
    }
};

//######################################################################
// Activity hoist trigger visitor
//
// Collects the variables read by a sensitivity list.

class ActivityHoistTriggerVisitor final : public VNVisitorConst {
    VscpSet& m_triggers;  // Trigger variables

    void visit(AstVarRef* nodep) override {
        if (nodep->access().isReadOrRW()) m_triggers.emplace(nodep->varScopep());
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    ActivityHoistTriggerVisitor(AstNode* nodep, VscpSet& triggers)
        : m_triggers{triggers} {
        iterateConst(nodep);
    }
};

//######################################################################
// Activity hoist visitor
//
// Splits eligible clocked blocks and records statistics.

class ActivityHoistVisitor final : public VNVisitor {
    std::unordered_map<const AstVarScope*, uint32_t>
        m_writeCounts;  // Write counts of candidate variables
    std::unordered_map<const AstVarScope*, uint32_t>
        m_otherWrites;  // Write counts outside candidate blocks
    std::unordered_map<AstVarScope*, AstAlways*> m_soleReader;  // Only reading block
    VscpSet m_outsideReads;  // Variables read outside their block
    V3SharedTmps m_tmps{"__VactNext", VVarType::MODULETEMP};  // Hoisted RHS values
    size_t m_blocks = 0;  // Number of hoisted blocks
    size_t m_calcStmts = 0;  // Number of hoisted computation statements
    size_t m_commits = 0;  // Number of register commits

    struct NbaInfo final {
        AstNodeAssign* m_assignp = nullptr;  // Original NBA assignment
        AstVarScope* m_targetp = nullptr;  // Assignment target
    };
    struct MovedInfo final {
        AstNodeAssign* m_assignp = nullptr;  // Moved assignment
        AstVarScope* m_lhsp = nullptr;  // Moved target
    };

    bool m_ok = true;  // True while hoisting is safe
    std::vector<NbaInfo> m_nbas;  // NBA assignments in the current block
    std::vector<MovedInfo> m_moveds;  // Commit assignments to move
    std::unordered_map<AstVarScope*, std::vector<uint32_t>>
        m_movedScope;  // Branch scope of each moved target
    std::unordered_map<AstVarScope*, uint32_t> m_insideWrites;  // Writes inside the current block
    std::vector<ExprRead> m_reads;  // Expression reads
    std::vector<uint32_t> m_branchStack;  // Current branch path
    uint32_t m_nextBranch = 0;  // Next branch id
    VscpSet m_triggers;  // Clock and reset triggers

    static bool eligibleLhs(AstNodeAssign* assignp, AstVarScope*& lhsp) {
        AstVarRef* const refp = VN_CAST(assignp->lhsp(), VarRef);
        if (!refp || !refp->access().isWriteOnly()) return false;
        lhsp = refp->varScopep();
        if (!isTrackedVar(lhsp)) return false;
        if (isExternallyVisible(lhsp)) return false;
        return true;
    }

    static bool isPrefix(const std::vector<uint32_t>& prefix, const std::vector<uint32_t>& value) {
        if (prefix.size() > value.size()) return false;
        return std::equal(prefix.begin(), prefix.end(), value.begin());
    }

    void collectExpr(AstNodeExpr* exprp, bool cond) {
        if (!m_ok) return;
        if (!ActivityHoistPureExprVisitor{exprp, m_triggers, cond}.ok()) {
            m_ok = false;
            return;
        }
        ActivityHoistReadVisitor{exprp, m_reads, m_branchStack, cond};
    }

    void scanList(AstNodeStmt* stmtsp) {
        for (AstNodeStmt* stmtp = stmtsp; stmtp && m_ok; stmtp = VN_AS(stmtp->nextp(), NodeStmt)) {
            scanStmt(stmtp);
        }
    }

    void scanStmt(AstNodeStmt* stmtp) {
        if (VN_IS(stmtp, Comment)) return;
        if (AstIf* const ifp = VN_CAST(stmtp, If)) {
            collectExpr(ifp->condp(), true);
            m_branchStack.emplace_back(m_nextBranch++);
            scanList(ifp->thensp());
            m_branchStack.pop_back();
            m_branchStack.emplace_back(m_nextBranch++);
            scanList(ifp->elsesp());
            m_branchStack.pop_back();
            return;
        }
        if (AstBegin* const beginp = VN_CAST(stmtp, Begin)) {
            scanList(beginp->stmtsp());
            return;
        }
        AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign);
        if (!assignp) {
            m_ok = false;
            return;
        }
        AstVarScope* lhsp = nullptr;
        if (!eligibleLhs(assignp, lhsp)) {
            m_ok = false;
            return;
        }
        ++m_insideWrites[lhsp];
        if (VN_IS(assignp, AssignDly)) {
            m_nbas.push_back(NbaInfo{assignp, lhsp});
        } else {
            if (m_movedScope.count(lhsp)) {
                m_ok = false;
                return;
            }
            m_movedScope.emplace(lhsp, m_branchStack);
            m_moveds.push_back(MovedInfo{assignp, lhsp});
        }
        collectExpr(assignp->rhsp(), false);
    }

    void transformList(AstNodeStmt* stmtsp, AstNodeStmt*& calcStmtsp) {
        for (AstNodeStmt* stmtp = stmtsp; stmtp;) {
            AstNodeStmt* const nextp = VN_AS(stmtp->nextp(), NodeStmt);
            if (AstIf* const ifp = VN_CAST(stmtp, If)) {
                transformList(ifp->thensp(), calcStmtsp);
                transformList(ifp->elsesp(), calcStmtsp);
                if (!ifp->thensp() && !ifp->elsesp()) {
                    VL_DO_DANGLING(pushDeletep(ifp->unlinkFrBack()), ifp);
                }
            } else if (AstBegin* const beginp = VN_CAST(stmtp, Begin)) {
                transformList(beginp->stmtsp(), calcStmtsp);
            } else if (AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign)) {
                if (VN_IS(assignp, AssignDly)) {
                    AstVarScope* const targetp = VN_AS(assignp->lhsp(), VarRef)->varScopep();
                    AstVar* const targetVarp = targetp->varp();
                    FileLine* const flp = assignp->fileline();
                    AstVarScope* const tempVscp = m_tmps.make(
                        flp, targetp->scopep(), targetVarp->dtypep(), targetVarp->shortName());
                    tempVscp->varp()->isInternal(true);
                    tempVscp->varp()->noReset(true);
                    tempVscp->varp()->trace(false);
                    AstNodeExpr* const rhsp = assignp->rhsp()->unlinkFrBack();
                    calcStmtsp = AstNode::addNext(
                        calcStmtsp,
                        new AstAssign{flp, new AstVarRef{flp, tempVscp, VAccess::WRITE}, rhsp});
                    assignp->rhsp(new AstVarRef{flp, tempVscp, VAccess::READ});
                    ++m_commits;
                } else {
                    assignp->unlinkFrBack();
                    calcStmtsp = AstNode::addNext(calcStmtsp, assignp);
                    ++m_calcStmts;
                }
            }
            stmtp = nextp;
        }
    }

    void tryHoist(AstAlways* alwaysp, AstActive* activep) {
        m_ok = true;
        m_nbas.clear();
        m_moveds.clear();
        m_movedScope.clear();
        m_insideWrites.clear();
        m_reads.clear();
        m_branchStack.clear();
        m_nextBranch = 0;

        scanList(alwaysp->stmtsp());
        if (!m_ok || (m_nbas.empty() && m_moveds.empty())) return;

        for (const NbaInfo& info : m_nbas) {
            if (m_movedScope.count(info.m_targetp)) return;
        }
        for (const auto& pair : m_insideWrites) {
            const auto it = m_writeCounts.find(pair.first);
            if (it == m_writeCounts.end() || it->second != pair.second) return;
        }
        for (const MovedInfo& info : m_moveds) {
            if (m_outsideReads.count(info.m_lhsp)) return;
            const auto it = m_soleReader.find(info.m_lhsp);
            if (it != m_soleReader.end() && it->second != alwaysp) return;
        }
        for (const ExprRead& read : m_reads) {
            const auto movedIt = m_movedScope.find(read.m_vscp);
            if (movedIt != m_movedScope.end()) {
                if (read.m_cond) return;
                if (!isPrefix(movedIt->second, read.m_branches)) return;
            } else if (!read.m_cond) {
                const auto otherIt = m_otherWrites.find(read.m_vscp);
                if (otherIt != m_otherWrites.end() && otherIt->second != 0) return;
            }
        }

        FileLine* const flp = alwaysp->fileline();
        AstNodeStmt* calcStmtsp = nullptr;
        transformList(alwaysp->stmtsp(), calcStmtsp);
        if (m_nbas.empty()) VL_DO_DANGLING(pushDeletep(alwaysp->unlinkFrBack()), alwaysp);
        AstAlways* const calcAlwaysp
            = new AstAlways{flp, VAlwaysKwd::ALWAYS_FF, nullptr, calcStmtsp};
        calcAlwaysp->activityNext(true);
        activep->addProcsp(calcAlwaysp);
        ++m_blocks;
    }

    void visit(AstActive* nodep) override {
        AstSenTree* const sentreep = nodep->sentreep();
        if (!sentreep || !sentreep->hasClocked()) return;
        m_triggers.clear();
        ActivityHoistTriggerVisitor{sentreep, m_triggers};

        std::vector<AstAlways*> alwaysps;
        for (AstNodeProcedure* procp = nodep->procsp(); procp;
             procp = VN_AS(procp->nextp(), NodeProcedure)) {
            if (AstAlways* const alwaysp = VN_CAST(procp, Always)) alwaysps.emplace_back(alwaysp);
        }
        for (AstAlways* const alwaysp : alwaysps) {
            if (alwaysp->keyword() != VAlwaysKwd::ALWAYS_FF
                && alwaysp->keyword() != VAlwaysKwd::ALWAYS) {
                continue;
            }
            tryHoist(alwaysp, nodep);
        }
    }

    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    explicit ActivityHoistVisitor(AstNetlist* nodep) {
        ActivityHoistWriteVisitor{nodep, m_writeCounts, m_otherWrites};
        ActivityHoistOutsideReadVisitor{nodep, m_writeCounts, m_soleReader, m_outsideReads};
        iterate(nodep);
        V3Stats::addStat("ActivityHoist, Blocks", m_blocks);
        V3Stats::addStat("ActivityHoist, Computation statements", m_calcStmts);
        V3Stats::addStat("ActivityHoist, Register commits", m_commits);
    }
};

}  // namespace

void V3ActivityHoist::hoistAll(AstNetlist* nodep) {
    if (!v3Global.opt.optActivityHoist()) return;
    UINFO(2, __FUNCTION__ << ":");
    { ActivityHoistVisitor{nodep}; }
    V3Global::dumpCheckGlobalTree("activity_hoist", 0, dumpTreeEitherLevel() >= 6);
}
