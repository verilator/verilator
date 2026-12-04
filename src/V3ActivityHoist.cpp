// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Move clocked computation into the act region
//
// Code available from: https://verilator.org
//
//*************************************************************************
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

class WriteCollector final : public VNVisitorConst {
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
    WriteCollector(AstNode* nodep, std::unordered_map<const AstVarScope*, uint32_t>& writeCounts,
                   std::unordered_map<const AstVarScope*, uint32_t>& otherWrites)
        : m_writeCounts{writeCounts}
        , m_otherWrites{otherWrites} {
        iterateConst(nodep);
    }
};

class PureExprChecker final : public VNVisitorConst {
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
    PureExprChecker(AstNode* nodep, const VscpSet& triggers, bool allowTriggerReads)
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

class ReadCollector final : public VNVisitorConst {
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
    ReadCollector(AstNode* nodep, std::vector<ExprRead>& reads,
                  const std::vector<uint32_t>& branches, bool cond)
        : m_reads{reads}
        , m_branches{branches}
        , m_cond{cond} {
        iterateConst(nodep);
    }
};

class OutsideReadChecker final : public VNVisitorConst {
    const AstAlways* const m_alwaysp;  // Block being checked
    const VscpSet& m_vars;  // Variables written by the block
    bool m_inside = false;  // True while inside the block
    bool m_outside = false;  // True when a variable is read outside

    void visit(AstAlways* nodep) override {
        if (nodep != m_alwaysp) {
            iterateChildrenConst(nodep);
            return;
        }
        VL_RESTORER(m_inside);
        m_inside = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstVarRef* nodep) override {
        if (!m_inside && nodep->access().isReadOrRW() && m_vars.count(nodep->varScopep())) {
            m_outside = true;
        }
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    OutsideReadChecker(AstNetlist* netlistp, AstAlways* alwaysp, const VscpSet& vars)
        : m_alwaysp{alwaysp}
        , m_vars{vars} {
        iterateConst(netlistp);
    }
    bool outside() const { return m_outside; }
};

class HoistVisitor final : public VNVisitor {
    AstNetlist* const m_rootp;  // Netlist root
    std::unordered_map<const AstVarScope*, uint32_t>
        m_writeCounts;  // Write counts of candidate variables
    std::unordered_map<const AstVarScope*, uint32_t>
        m_otherWrites;  // Write counts outside candidate blocks
    uint32_t m_tempNum = 0;  // Next temporary variable number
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
        if (!PureExprChecker{exprp, m_triggers, cond}.ok()) {
            m_ok = false;
            return;
        }
        ReadCollector{exprp, m_reads, m_branchStack, cond};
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
                if (!ifp->thensp() && !ifp->elsesp()) ifp->unlinkFrBack()->deleteTree();
            } else if (AstBegin* const beginp = VN_CAST(stmtp, Begin)) {
                transformList(beginp->stmtsp(), calcStmtsp);
            } else if (AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign)) {
                if (VN_IS(assignp, AssignDly)) {
                    AstVarScope* const targetp = VN_AS(assignp->lhsp(), VarRef)->varScopep();
                    AstVar* const targetVarp = targetp->varp();
                    FileLine* const flp = assignp->fileline();
                    AstScope* const scopep = targetp->scopep();
                    const std::string name
                        = "__VactNext__" + targetVarp->shortName() + "_" + cvtToStr(m_tempNum++);
                    AstVar* const newVarp
                        = new AstVar{flp, VVarType::MODULETEMP, name, targetVarp->dtypep()};
                    newVarp->isInternal(true);
                    newVarp->noReset(true);
                    scopep->modp()->addStmtsp(newVarp);
                    AstVarScope* const tempVscp = new AstVarScope{flp, scopep, newVarp};
                    scopep->addVarsp(tempVscp);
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
        if (!m_moveds.empty()) {
            VscpSet movedVars;
            for (const MovedInfo& info : m_moveds) movedVars.emplace(info.m_lhsp);
            if (OutsideReadChecker{m_rootp, alwaysp, movedVars}.outside()) return;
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
        if (m_nbas.empty()) alwaysp->unlinkFrBack()->deleteTree();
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
        for (AstSenItem* sip = sentreep->sensesp(); sip; sip = VN_AS(sip->nextp(), SenItem)) {
            sip->sensp()->foreach([this](AstVarRef* refp) {
                if (refp->access().isReadOrRW()) m_triggers.emplace(refp->varScopep());
            });
        }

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
    explicit HoistVisitor(AstNetlist* nodep)
        : m_rootp{nodep} {
        WriteCollector{nodep, m_writeCounts, m_otherWrites};
        iterate(nodep);
        V3Stats::addStat("ActivityHoist, Blocks", m_blocks);
        V3Stats::addStat("ActivityHoist, Computation statements", m_calcStmts);
        V3Stats::addStat("ActivityHoist, Register commits", m_commits);
    }
};

class ActivityHoistVisitor final : public VNVisitor {
    void visit(AstNetlist* nodep) override { HoistVisitor{nodep}; }
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    explicit ActivityHoistVisitor(AstNetlist* nodep) { iterate(nodep); }
};

}  // namespace

void V3ActivityHoist::hoistAll(AstNetlist* nodep) {
    if (!v3Global.opt.optActivityHoist()) return;
    UINFO(2, __FUNCTION__ << ":");
    { ActivityHoistVisitor{nodep}; }
    V3Global::dumpCheckGlobalTree("activity_hoist", 0, dumpTreeEitherLevel() >= 6);
}
