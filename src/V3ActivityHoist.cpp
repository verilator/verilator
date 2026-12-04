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
    std::unordered_map<const AstVarScope*, uint32_t>& m_writeCounts;
    std::unordered_map<const AstVarScope*, uint32_t>& m_otherWrites;
    bool m_inDly = false;
    bool m_inOnce = false;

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
    bool m_ok = true;
    const AstVarScope* const m_clockp;

    void visit(AstVarRef* nodep) override {
        if (!nodep->access().isReadOnly()) m_ok = false;
        if (nodep->varScopep() == m_clockp) m_ok = false;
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
    PureExprChecker(AstNode* nodep, AstVarScope* clockp)
        : m_clockp{clockp} {
        iterateConst(nodep);
    }
    bool ok() const { return m_ok; }
};

class StableReadChecker final : public VNVisitorConst {
    bool m_ok = true;
    const VscpSet& m_movedVars;
    const std::unordered_map<const AstVarScope*, uint32_t>& m_otherWrites;
    const AstVarScope* const m_clockp;

    void visit(AstVarRef* nodep) override {
        if (!nodep->access().isReadOnly()) {
            m_ok = false;
            return;
        }
        AstVarScope* const vscp = nodep->varScopep();
        if (vscp == m_clockp) {
            m_ok = false;
            return;
        }
        if (m_movedVars.count(vscp)) return;
        const auto it = m_otherWrites.find(vscp);
        if (it != m_otherWrites.end() && it->second != 0) m_ok = false;
    }
    void visit(AstNode* nodep) override {
        if (m_ok) iterateChildrenConst(nodep);
    }

public:
    StableReadChecker(AstNode* nodep, AstVarScope* clockp, const VscpSet& movedVars,
                      const std::unordered_map<const AstVarScope*, uint32_t>& otherWrites)
        : m_movedVars{movedVars}
        , m_otherWrites{otherWrites}
        , m_clockp{clockp} {
        iterateConst(nodep);
    }
    bool ok() const { return m_ok; }
};

class OutsideReadChecker final : public VNVisitorConst {
    const AstAlways* const m_alwaysp;
    const VscpSet& m_vars;
    bool m_inside = false;
    bool m_outside = false;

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
    AstNetlist* const m_rootp;
    std::unordered_map<const AstVarScope*, uint32_t> m_writeCounts;
    std::unordered_map<const AstVarScope*, uint32_t> m_otherWrites;
    uint32_t m_tempNum = 0;
    size_t m_blocks = 0;
    size_t m_calcStmts = 0;
    size_t m_commits = 0;

    struct AssignInfo final {
        AstNodeAssign* m_assignp = nullptr;
        AstVarScope* m_lhsp = nullptr;
        bool m_dly = false;
    };

    static bool eligibleLhs(AstNodeAssign* assignp, AstVarScope*& lhsp) {
        AstVarRef* const refp = VN_CAST(assignp->lhsp(), VarRef);
        if (!refp || !refp->access().isWriteOnly()) return false;
        lhsp = refp->varScopep();
        if (!isTrackedVar(lhsp)) return false;
        if (isExternallyVisible(lhsp)) return false;
        return true;
    }

    void tryHoist(AstAlways* alwaysp, AstActive* activep, AstVarScope* clockp) {
        std::vector<AssignInfo> infos;
        VscpSet movedVars;
        for (AstNodeStmt* stmtp = alwaysp->stmtsp(); stmtp;
             stmtp = VN_AS(stmtp->nextp(), NodeStmt)) {
            if (VN_IS(stmtp, Comment)) continue;
            AssignInfo info;
            info.m_assignp = VN_CAST(stmtp, NodeAssign);
            if (!info.m_assignp) return;
            info.m_dly = VN_IS(stmtp, AssignDly);
            AstVarScope* lhsp = nullptr;
            if (!eligibleLhs(info.m_assignp, lhsp)) return;
            info.m_lhsp = lhsp;
            if (m_writeCounts.at(lhsp) != 1) return;
            if (!PureExprChecker{info.m_assignp->rhsp(), clockp}.ok()) return;
            if (!info.m_dly) movedVars.emplace(lhsp);
            infos.emplace_back(info);
        }
        if (infos.empty()) return;

        for (const AssignInfo& info : infos) {
            if (!StableReadChecker{info.m_assignp->rhsp(), clockp, movedVars, m_otherWrites}
                     .ok()) {
                return;
            }
        }
        if (!movedVars.empty() && OutsideReadChecker{m_rootp, alwaysp, movedVars}.outside()) {
            return;
        }

        FileLine* const flp = alwaysp->fileline();
        AstScope* const scopep = infos.front().m_lhsp->scopep();
        AstNodeStmt* calcStmtsp = nullptr;
        AstNodeStmt* nbaStmtsp = nullptr;
        for (const AssignInfo& info : infos) {
            AstNodeAssign* const assignp = info.m_assignp;
            if (!info.m_dly) {
                assignp->unlinkFrBack();
                calcStmtsp = AstNode::addNext(calcStmtsp, assignp);
                ++m_calcStmts;
                continue;
            }
            AstVar* const lhsVarp = info.m_lhsp->varp();
            const std::string name
                = "__VactNext__" + lhsVarp->shortName() + "_" + cvtToStr(m_tempNum++);
            AstVar* const newVarp = new AstVar{flp, VVarType::MODULETEMP, name, lhsVarp->dtypep()};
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
            assignp->unlinkFrBack();
            nbaStmtsp = AstNode::addNext(nbaStmtsp, assignp);
            ++m_commits;
        }

        if (nbaStmtsp) {
            alwaysp->addStmtsp(nbaStmtsp);
        } else {
            alwaysp->unlinkFrBack()->deleteTree();
        }
        AstAlways* const calcAlwaysp
            = new AstAlways{flp, VAlwaysKwd::ALWAYS_FF, nullptr, calcStmtsp};
        calcAlwaysp->activityNext(true);
        activep->addProcsp(calcAlwaysp);
        ++m_blocks;
    }

    void visit(AstActive* nodep) override {
        AstSenTree* const sentreep = nodep->sentreep();
        if (!sentreep) return;
        AstSenItem* const sip = sentreep->sensesp();
        if (!sip || sip->nextp()) return;
        if (sip->edgeType() != VEdgeType::ET_POSEDGE && sip->edgeType() != VEdgeType::ET_NEGEDGE) {
            return;
        }
        const AstVarRef* const clockRefp = VN_CAST(sip->sensp(), VarRef);
        if (!clockRefp) return;
        AstVarScope* const clockp = clockRefp->varScopep();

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
            tryHoist(alwaysp, nodep, clockp);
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
