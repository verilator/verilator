// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Builder for sensitivity checking expressions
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
// SenExprBuilder constructs the initialization, pre-update, trigger, and
// post-update AST for AstSenTree and AstSenItem nodes.
//
// For each sensitivity expression, it allocates previous-value (and, for
// non-simple expressions, current-value) temporaries, guards member accesses
// and method calls through nullable references (class handles and virtual
// interfaces), and produces the trigger predicate along with the statements
// that maintain state across evaluation rounds.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3SenExprBuilder.h"

//######################################################################
// SenExprBuilder implementation

bool SenExprBuilder::isSupportedDType(AstNodeDType* dtypep) {
    dtypep = dtypep->skipRefp();
    if (VN_IS(dtypep, BasicDType)) return true;
    if (VN_IS(dtypep, PackArrayDType)) return true;
    if (VN_IS(dtypep, UnpackArrayDType)) return isSupportedDType(dtypep->subDTypep());
    if (VN_IS(dtypep, NodeUOrStructDType)) return true;  // All are packed at the moment
    // Per IEEE, detects reference object pointer changes, not contents of the class changes
    if (VN_IS(dtypep, ClassRefDType)) return true;
    return false;
}

bool SenExprBuilder::isSimpleExpr(const AstNode* const exprp) {
    return exprp->forall([](const AstNode* const nodep) {
        return VN_IS(nodep, Const) || VN_IS(nodep, NodeVarRef) || VN_IS(nodep, Sel)
               || VN_IS(nodep, NodeSel) || VN_IS(nodep, MemberRef) || VN_IS(nodep, CMethodHard);
    });
}

bool SenExprBuilder::isNullableRef(const AstNodeExpr* const refp) {
    if (!refp->dtypep()) return false;
    const AstNodeDType* const dtypep = refp->dtypep()->skipRefp();
    const AstIfaceRefDType* const ifaceDtypep = VN_CAST(dtypep, IfaceRefDType);
    return VN_IS(dtypep, ClassRefDType) || (ifaceDtypep && ifaceDtypep->isVirtual());
}

std::vector<const AstNodeExpr*> SenExprBuilder::nullableBases(const AstNodeExpr* exprp) {
    std::vector<const AstNodeExpr*> bases;
    exprp->foreach([&](const AstNode* nodep) {
        const AstNodeExpr* fromp = nullptr;
        if (const AstMemberRef* const memberRefp = VN_CAST(nodep, MemberRef)) {
            fromp = memberRefp->fromp();
        } else if (const AstCMethodCall* const cMethodCallp = VN_CAST(nodep, CMethodCall)) {
            fromp = cMethodCallp->fromp();
        }
        if (fromp && isNullableRef(fromp)) bases.push_back(fromp);
    });
    return bases;
}

AstNodeExpr* SenExprBuilder::makeNullGuard(FileLine* flp,
                                           const std::vector<const AstNodeExpr*>& bases) {
    AstNodeExpr* guardp = nullptr;
    // Walk backwards so an outer base is checked before the nested base that
    // dereferences it.
    for (auto it = bases.rbegin(); it != bases.rend(); ++it) {
        AstNodeExpr* const nullp = new AstConst{flp, AstConst::Null{}};
        // const_cast safe: cloneTree doesn't modify the source
        AstNodeExpr* const checkp
            = new AstNeq{flp, const_cast<AstNodeExpr*>(*it)->cloneTree(false), nullp};
        guardp = guardp ? new AstLogAnd{flp, guardp, checkp} : checkp;
    }
    return guardp;
}

AstVarScope* SenExprBuilder::createTemp(const std::string& name, AstNodeDType* dtypep) {
    // Not shared between instances, as the users might move the variables into processes
    FileLine* const flp = m_scopep->fileline();
    AstVar* const varp = new AstVar{flp, VVarType::MODULETEMP, name, dtypep};
    varp->isInternal(true);
    m_scopep->modp()->addStmtsp(varp);
    AstVarScope* const vscp = new AstVarScope{flp, m_scopep, varp};
    m_scopep->addVarsp(vscp);
    m_results.m_vars.push_back(varp);
    return vscp;
}

AstVarScope* SenExprBuilder::createTemp(AstNodeExpr* exprp) {
    // For readability, use the scoped signal name if the trigger is a simple AstVarRef
    string name;
    if (const AstVarRef* const refp = VN_CAST(exprp, VarRef)) {
        const AstVarScope* const vscp = refp->varScopep();
        name = "__" + vscp->scopep()->nameDotless() + "__" + vscp->varp()->name();
        name = m_prevNames.get(name);
    } else {
        name = m_prevNames.get(exprp);
    }
    return createTemp(name, exprp->dtypep());
}

AstNodeStmt* SenExprBuilder::wrapStmtWithNullChecks(FileLine* flp, AstNodeStmt* stmtp,
                                                    const std::vector<const AstNodeExpr*>& bases) {
    AstNodeExpr* const guardp = makeNullGuard(flp, bases);
    return guardp ? new AstIf{flp, guardp, stmtp} : stmtp;
}

AstNodeExpr* SenExprBuilder::wrapExprWithNullChecks(FileLine* flp, AstNodeExpr* exprp,
                                                    const std::vector<const AstNodeExpr*>& bases) {
    AstNodeExpr* const guardp = makeNullGuard(flp, bases);
    if (!guardp) return exprp;
    AstNodeExpr* const falsep = new AstConst{flp, AstConst::BitFalse{}};
    // Don't use AstNullCheck here: it reports a null pointer error, while a
    // trigger with a null base must not fire.
    AstNodeExpr* const condp = new AstCond{flp, guardp, exprp, falsep};
    condp->dtypeSetBit();
    return condp;
}

AstNodeExpr* SenExprBuilder::getCurr(AstNodeExpr* exprp) {
    // For simple expressions like varrefs or selects, just use them directly
    if (isSimpleExpr(exprp)) return exprp->cloneTree(false);

    // Create the 'current value' variable
    FileLine* const flp = exprp->fileline();
    const auto result = m_curr.emplace(*exprp, nullptr);
    if (result.second) result.first->second = createTemp(exprp);
    AstVarScope* const currp = result.first->second;

    // Collect null guards for member accesses through nullable references
    const std::vector<const AstNodeExpr*> bases = nullableBases(exprp);

    // Add pre update if it does not exist yet in this round
    if (m_hasPreUpdate.emplace(*currp).second) {
        m_results.m_preUpdates.push_back(wrapStmtWithNullChecks(
            flp,
            new AstAssign{flp, new AstVarRef{flp, currp, VAccess::WRITE}, exprp->cloneTree(false)},
            bases));
    }
    return new AstVarRef{flp, currp, VAccess::READ};
}

AstVarScope* SenExprBuilder::getPrev(AstNodeExpr* exprp) {
    FileLine* const flp = exprp->fileline();
    const auto rdCurr = [this, exprp]() { return getCurr(exprp); };

    // Collect null guards for member accesses through nullable references
    const std::vector<const AstNodeExpr*> bases = nullableBases(exprp);

    AstNode* scopeExprp = exprp;
    if (const AstVarRef* const refp = VN_CAST(exprp, VarRef)) scopeExprp = refp->varScopep();
    // Create the 'previous value' variable
    const auto pair = m_prev.emplace(*scopeExprp, nullptr);
    if (pair.second) {
        AstVarScope* const prevp = createTemp(exprp);
        pair.first->second = prevp;
        // Add the initializer init (guarded if through a nullable reference)
        AstAssign* const initp = new AstAssign{flp, new AstVarRef{flp, prevp, VAccess::WRITE},
                                               exprp->cloneTree(false)};
        m_results.m_inits.push_back(wrapStmtWithNullChecks(flp, initp, bases));
    }

    AstVarScope* const prevp = pair.first->second;

    const auto wrPrev = [flp, prevp]() { return new AstVarRef{flp, prevp, VAccess::WRITE}; };

    // Add post update if it does not exist yet
    if (m_hasPostUpdate.emplace(*exprp).second) {
        AstNodeDType* const exprDtp = exprp->dtypep()->skipRefp();
        if (!isSupportedDType(exprDtp)) {
            exprp->v3warn(
                E_UNSUPPORTED,
                "Unsupported: Cannot detect changes on expression of complex type "
                    << exprDtp->prettyDTypeNameQ() << "\n"
                    << exprp->warnMore()
                    << "... May be caused by combinational cycles reported with UNOPTFLAT");
            return prevp;
        }
        if (VN_IS(exprDtp, UnpackArrayDType)) {
            AstCMethodHard* const cmhp
                = new AstCMethodHard{flp, wrPrev(), VCMethod::UNPACKED_ASSIGN, rdCurr()};
            cmhp->dtypeSetVoid();
            m_results.m_postUpdates.push_back(
                wrapStmtWithNullChecks(flp, cmhp->makeStmt(), bases));
        } else {
            m_results.m_postUpdates.push_back(
                wrapStmtWithNullChecks(flp, new AstAssign{flp, wrPrev(), rdCurr()}, bases));
        }
    }

    return prevp;
}

std::pair<AstNodeExpr*, bool> SenExprBuilder::createTerm(const AstSenItem* senItemp) {
    FileLine* const flp = senItemp->fileline();
    AstNodeExpr* const senp = senItemp->sensp();

    // Collect null guards for member accesses through class or dynamic-scope handles
    // that may be null (for example, before the creating process has started).
    const std::vector<const AstNodeExpr*> bases = nullableBases(senp);

    const auto currp = [this, senp]() { return getCurr(senp); };
    const auto prevp
        = [this, flp, senp]() { return new AstVarRef{flp, getPrev(senp), VAccess::READ}; };
    const auto lsb = [flp](AstNodeExpr* opp) { return new AstSel{flp, opp, 0, 1}; };

    // All event signals should be 1-bit at this point
    switch (senItemp->edgeType()) {
    case VEdgeType::ET_CHANGED:
    case VEdgeType::ET_HYBRID: {
        // If a change sense folded to a constant, run it once at time 0 only
        if (VN_IS(senp, Const)) return {new AstConst{flp, AstConst::BitFalse{}}, true};
        // Hybrid needs to run on startup
        const bool fireAtInit = senItemp->edgeType() == VEdgeType::ET_HYBRID;
        if (VN_IS(senp->dtypep()->skipRefp(), UnpackArrayDType)) {
            // operand order reversed to avoid calling neq() method on non-VlUnpacked type, see
            // issue #5125
            AstCMethodHard* const resultp
                = new AstCMethodHard{flp, prevp(), VCMethod::UNPACKED_NEQ, currp()};
            resultp->dtypeSetBit();
            return {wrapExprWithNullChecks(flp, resultp, bases), fireAtInit};
        }
        return {wrapExprWithNullChecks(flp, new AstNeq{flp, currp(), prevp()}, bases), fireAtInit};
    }
    case VEdgeType::ET_BOTHEDGE:  //
        return {wrapExprWithNullChecks(flp, lsb(new AstXor{flp, currp(), prevp()}), bases), false};
    case VEdgeType::ET_POSEDGE:  //
        return {wrapExprWithNullChecks(
                    flp, lsb(new AstAnd{flp, currp(), new AstNot{flp, prevp()}}), bases),
                false};
    case VEdgeType::ET_NEGEDGE:  //
        return {wrapExprWithNullChecks(
                    flp, lsb(new AstAnd{flp, new AstNot{flp, currp()}, prevp()}), bases),
                false};
    case VEdgeType::ET_EVENT: {
        UASSERT_OBJ(v3Global.hasEvents(), senItemp, "Inconsistent");

        AstNodeExpr* firedp;
        if (m_dynamic) {
            // Snapshot the global event fire sequence per waiter instead of calling clearFired()
            // so entering a dynamic wait cannot clear events for other listeners.
            if (!m_eventFireSeqVscp) {
                AstNodeExpr* const symSeqp = new AstCExpr{flp, "vlSymsp->__Vm_eventFireSeq", 64};
                symSeqp->dtypeSetUInt64();
                m_eventFireSeqVscp = createTemp(m_prevNames.get("eventFireSeq"),
                                                senItemp->findUInt64DType());
                m_results.m_inits.push_back(new AstAssign{
                    flp, new AstVarRef{flp, m_eventFireSeqVscp, VAccess::WRITE}, symSeqp});
                m_results.m_postUpdates.push_back(new AstAssign{
                    flp, new AstVarRef{flp, m_eventFireSeqVscp, VAccess::WRITE},
                    symSeqp->cloneTree(false)});
            }
            AstCMethodHard* const callp
                = new AstCMethodHard{flp, currp(), VCMethod::EVENT_FIRE_SEQ};
            callp->dtypeSetUInt64();
            AstNodeExpr* const gtSeqp
                = new AstGt{flp, callp, new AstVarRef{flp, m_eventFireSeqVscp, VAccess::READ}};
            firedp = wrapExprWithNullChecks(flp, gtSeqp, bases);
        } else {
            // Clear 'fired' state when done (guarded if through a nullable reference)
            // The event is modified, so the select (e.g. assoc array) must be an lvalue
            AstNodeExpr* const clearFromp = currp();
            AstNodeExpr* const targetp = clearFromp->getVAccessTargetRecurse();
            if (AstNodeVarRef* const refp = VN_CAST(targetp, NodeVarRef)) {
                refp->access(VAccess::WRITE);
            } else if (AstMemberRef* const refp = VN_CAST(targetp, MemberRef)) {
                // An event member itself is not written, only the container selected from
                if (refp != clearFromp) refp->access(VAccess::WRITE);
            }
            AstCMethodHard* const clearp
                = new AstCMethodHard{flp, clearFromp, VCMethod::EVENT_CLEAR_FIRED};
            clearp->dtypeSetVoid();
            m_results.m_postUpdates.push_back(
                wrapStmtWithNullChecks(flp, clearp->makeStmt(), bases));

            // Get 'fired' state
            AstCMethodHard* const callp
                = new AstCMethodHard{flp, currp(), VCMethod::EVENT_IS_FIRED};
            callp->dtypeSetBit();
            firedp = wrapExprWithNullChecks(flp, callp, bases);
        }
        // Do not trigger user named-event processes after $finish.
        AstNodeExpr* const notFinishp
            = new AstCExpr{flp,
                           "VL_LIKELY(!vlSymsp->_vm_contextp__->gotFinish() && "
                           "!vlSymsp->_vm_contextp__->finishPending())",
                           1};
        return {new AstLogAnd{flp, notFinishp, firedp}, false};
    }
    case VEdgeType::ET_TRUE:  //
        return {currp(), false};
    default:  // LCOV_EXCL_START
        senItemp->v3fatalSrc("Unknown edge type");
        return {nullptr, false};
    }  // LCOV_EXCL_STOP
}

std::pair<AstNodeExpr*, bool> SenExprBuilder::build(const AstSenItem* senItemp) {
    auto term = createTerm(senItemp);
    if (AstNodeExpr* const condp = senItemp->condp()) {
        term.first = new AstAnd{senItemp->fileline(), condp->cloneTreePure(false), term.first};
    }
    return term;
}

std::pair<AstNodeExpr*, bool> SenExprBuilder::build(const AstSenTree* senTreep) {
    FileLine* const flp = senTreep->fileline();
    AstNodeExpr* resultp = nullptr;
    bool firedAtInitialization = false;
    for (const AstSenItem* const senItemp : senTreep->sensespList()) {
        const auto& pair = build(senItemp);
        if (AstNodeExpr* const termp = pair.first) {
            resultp = resultp ? new AstOr{flp, resultp, termp} : termp;
            firedAtInitialization |= pair.second;
        }
    }
    return {resultp, firedAtInitialization};
}

AstNodeExpr* SenExprBuilder::guardExpr(AstNodeExpr* exprp) {
    return wrapExprWithNullChecks(exprp->fileline(), exprp, nullableBases(exprp));
}

SenExprBuilder::Results SenExprBuilder::getResultsAndClearUpdates() {
    m_hasPreUpdate.clear();
    m_hasPostUpdate.clear();
    m_eventFireSeqVscp = nullptr;
    Results ans = std::move(m_results);
    m_results = {};
    return ans;
}

SenExprBuilder::Results SenExprBuilder::getAndClearResults() {
    m_curr.clear();
    m_prev.clear();
    m_hasPreUpdate.clear();
    m_hasPostUpdate.clear();
    m_eventFireSeqVscp = nullptr;
    return std::move(m_results);
}
