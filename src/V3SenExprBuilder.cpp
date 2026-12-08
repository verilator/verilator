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

#include "V3LinkLValue.h"

//######################################################################
// Lift nullable receiver checks along the statement's actual control flow, so a null
// receiver is only checked where it is dereferenced. A null receiver exits the block.
// Visit only original nodes: inserted checks have already been processed.

class SenExprBuilder::GuardVisitor final : public VNVisitor {
    SenExprBuilder& m_builder;  // Allocates temporaries in the enclosing scope
    AstJumpBlock* const m_blockp;  // Exit for an unevaluable statement
    AstNodeStmt* m_stmtsp = nullptr;  // Checks lifted before the current statement

    void addStmtsp(AstNodeStmt* stmtp) { m_stmtsp = AstNode::addNextNull(m_stmtsp, stmtp); }

    AstNodeStmt* lift(AstNodeExpr* exprp) {
        VL_RESTORER(m_stmtsp);
        m_stmtsp = nullptr;
        iterate(exprp);
        return m_stmtsp;
    }

    void guardReceiver(AstNodeExpr* const fromp) {
        if (!isNullableRef(fromp)) return;
        FileLine* const flp = fromp->fileline();
        AstVarScope* const receiverp = m_builder.createTemp(fromp);
        fromp->replaceWith(new AstVarRef{flp, receiverp, VAccess::READ});
        V3LinkLValue::linkLValueSet(fromp, VAccess::READ);
        addStmtsp(new AstAssign{flp, new AstVarRef{flp, receiverp, VAccess::WRITE}, fromp});
        addStmtsp(new AstIf{flp,
                            new AstEq{flp, new AstVarRef{flp, receiverp, VAccess::READ},
                                      new AstConst{flp, AstConst::Null{}}},
                            new AstJumpGo{flp, m_blockp}});
    }

    void visit(AstMemberRef* nodep) override {
        iterateAndNextConstNull(nodep->fromp());
        guardReceiver(nodep->fromp());
    }
    void visit(AstCMethodCall* nodep) override {
        iterateAndNextConstNull(nodep->fromp());
        guardReceiver(nodep->fromp());
        iterateAndNextConstNull(nodep->argsp());
    }
    void visit(AstCMethodHard* nodep) override {
        iterateAndNextConstNull(nodep->fromp());
        if (nodep->usePtr()) guardReceiver(nodep->fromp());
        iterateAndNextConstNull(nodep->pinsp());
        iterateAndNextConstNull(nodep->withp());
    }

    void visit(AstExprStmt* nodep) override {
        iterateAndNextConstNull(nodep->stmtsp());
        if (nodep->stmtsp()) addStmtsp(nodep->stmtsp()->unlinkFrBackWithNext());
        iterate(nodep->resultp());
        nodep->replaceWith(nodep->resultp()->unlinkFrBack());
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }

    void visit(AstCond* nodep) override {
        iterate(nodep->condp());
        AstNodeStmt* const thenp = lift(nodep->thenp());
        AstNodeStmt* const elsep = lift(nodep->elsep());
        if (!thenp && !elsep) return;
        FileLine* const flp = nodep->fileline();
        AstVarScope* const valuep = m_builder.createTemp(nodep);
        AstIf* const ifp = new AstIf{flp, nodep->condp()->unlinkFrBack(), thenp, elsep};
        ifp->addThensp(new AstAssign{flp, new AstVarRef{flp, valuep, VAccess::WRITE},
                                     nodep->thenp()->unlinkFrBack()});
        ifp->addElsesp(new AstAssign{flp, new AstVarRef{flp, valuep, VAccess::WRITE},
                                     nodep->elsep()->unlinkFrBack()});
        addStmtsp(ifp);
        nodep->replaceWith(new AstVarRef{flp, valuep, VAccess::READ});
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }

    // The right operand is evaluated only if the left one is true for '&&', false for '||'
    void visitLogical(AstNodeBiop* nodep, bool isOr) {
        iterate(nodep->lhsp());
        AstNodeStmt* const rhsStmtsp = lift(nodep->rhsp());
        if (!rhsStmtsp) return;
        FileLine* const flp = nodep->fileline();
        AstVarScope* const valuep = m_builder.createTemp(nodep);
        addStmtsp(new AstAssign{flp, new AstVarRef{flp, valuep, VAccess::WRITE},
                                nodep->lhsp()->unlinkFrBack()});
        rhsStmtsp->addNext(new AstAssign{flp, new AstVarRef{flp, valuep, VAccess::WRITE},
                                         nodep->rhsp()->unlinkFrBack()});
        AstNodeExpr* const condp = new AstVarRef{flp, valuep, VAccess::READ};
        addStmtsp(isOr ? new AstIf{flp, condp, nullptr, rhsStmtsp}
                       : new AstIf{flp, condp, rhsStmtsp});
        nodep->replaceWith(new AstVarRef{flp, valuep, VAccess::READ});
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }
    void visit(AstLogAnd* nodep) override { visitLogical(nodep, false); }
    void visit(AstLogOr* nodep) override { visitLogical(nodep, true); }
    void visit(AstNodeStmt* nodep) override {
        VL_RESTORER(m_stmtsp);
        m_stmtsp = nullptr;
        iterateChildrenConst(nodep);
        if (m_stmtsp) nodep->addHereThisAsNext(m_stmtsp);
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    GuardVisitor(SenExprBuilder& builder, AstJumpBlock* blockp)
        : m_builder{builder}
        , m_blockp{blockp} {
        iterateAndNextConstNull(blockp->stmtsp());
    }
};

//######################################################################
// Detect whether a subtree dereferences a nullable reference.

class SenExprBuilder::NullableBaseVisitor final : public VNVisitorConst {
    bool m_found = false;  // Found a nullable dereference

    void visit(AstMemberRef* nodep) override {
        m_found |= isNullableRef(nodep->fromp());
        visit(static_cast<AstNode*>(nodep));
    }
    void visit(AstCMethodCall* nodep) override {
        m_found |= isNullableRef(nodep->fromp());
        visit(static_cast<AstNode*>(nodep));
    }
    void visit(AstCMethodHard* nodep) override {
        if (nodep->usePtr()) m_found |= isNullableRef(nodep->fromp());
        visit(static_cast<AstNode*>(nodep));
    }
    void visit(AstNode* nodep) override {
        if (!m_found) iterateChildrenConst(nodep);
    }

public:
    explicit NullableBaseVisitor(AstNode* rootp) { iterateConst(rootp); }
    bool found() const { return m_found; }
};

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

bool SenExprBuilder::hasNullableBase(AstNode* nodep) { return NullableBaseVisitor{nodep}.found(); }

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
    // Not shared between instances, as the users might move the variables into processes
    FileLine* const flp = m_scopep->fileline();
    AstVar* const varp = new AstVar{flp, VVarType::MODULETEMP, name, exprp->dtypep()};
    varp->isInternal(true);
    m_scopep->modp()->addStmtsp(varp);
    AstVarScope* const vscp = new AstVarScope{flp, m_scopep, varp};
    m_scopep->addVarsp(vscp);
    m_results.m_vars.push_back(varp);
    return vscp;
}

AstNodeStmt* SenExprBuilder::guardStmt(AstNodeStmt* stmtp) {
    if (!hasNullableBase(stmtp)) return stmtp;
    AstJumpBlock* const blockp = new AstJumpBlock{stmtp->fileline(), stmtp};
    GuardVisitor{*this, blockp};
    return blockp;
}

AstNodeExpr* SenExprBuilder::getCurr(AstNodeExpr* exprp) {
    // For simple expressions like varrefs or selects, just use them directly
    if (isSimpleExpr(exprp)) return exprp->cloneTree(false);

    // Create the 'current value' variable
    FileLine* const flp = exprp->fileline();
    const auto result = m_curr.emplace(*exprp, nullptr);
    if (result.second) result.first->second = createTemp(exprp);
    AstVarScope* const currp = result.first->second;

    // Add pre update if it does not exist yet in this round
    if (m_hasPreUpdate.emplace(*currp).second) {
        m_results.m_preUpdates.push_back(guardStmt(new AstAssign{
            flp, new AstVarRef{flp, currp, VAccess::WRITE}, exprp->cloneTree(false)}));
    }
    return new AstVarRef{flp, currp, VAccess::READ};
}

AstVarScope* SenExprBuilder::getPrev(AstNodeExpr* exprp) {
    FileLine* const flp = exprp->fileline();
    const auto rdCurr = [this, exprp]() { return getCurr(exprp); };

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
        m_results.m_inits.push_back(guardStmt(initp));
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
            m_results.m_postUpdates.push_back(guardStmt(cmhp->makeStmt()));
        } else {
            m_results.m_postUpdates.push_back(guardStmt(new AstAssign{flp, wrPrev(), rdCurr()}));
        }
    }

    return prevp;
}

std::pair<AstNodeExpr*, bool> SenExprBuilder::createTerm(const AstSenItem* senItemp) {
    FileLine* const flp = senItemp->fileline();
    AstNodeExpr* const senp = senItemp->sensp();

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
            return {guardExpr(resultp), fireAtInit};
        }
        return {guardExpr(new AstNeq{flp, currp(), prevp()}), fireAtInit};
    }
    case VEdgeType::ET_BOTHEDGE:  //
        return {guardExpr(lsb(new AstXor{flp, currp(), prevp()})), false};
    case VEdgeType::ET_POSEDGE:  //
        return {guardExpr(lsb(new AstAnd{flp, currp(), new AstNot{flp, prevp()}})), false};
    case VEdgeType::ET_NEGEDGE:  //
        return {guardExpr(lsb(new AstAnd{flp, new AstNot{flp, currp()}, prevp()})), false};
    case VEdgeType::ET_EVENT: {
        UASSERT_OBJ(v3Global.hasEvents(), senItemp, "Inconsistent");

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
        AstNodeStmt* const clearStmtp = guardStmt(clearp->makeStmt());
        m_results.m_postUpdates.push_back(clearStmtp);
        m_results.m_destructivePostUpdates.push_back(clearStmtp);

        // Get 'fired' state
        AstCMethodHard* const callp = new AstCMethodHard{flp, currp(), VCMethod::EVENT_IS_FIRED};
        callp->dtypeSetBit();
        AstNodeExpr* const firedp = guardExpr(callp);
        // Do not trigger user named-event processes after $finish.
        AstNodeExpr* const notFinishp
            = new AstCExpr{flp,
                           "VL_LIKELY(!vlSymsp->_vm_contextp__->gotFinish() && "
                           "!vlSymsp->_vm_contextp__->finishPending())",
                           1};
        return {new AstLogAnd{flp, notFinishp, firedp}, false};
    }
    case VEdgeType::ET_TRUE:
        // An unevaluable level is false, not the value from a previous evaluation
        return {hasNullableBase(senp) ? guardExpr(senp->cloneTree(false)) : currp(), false};
    default:  // LCOV_EXCL_START
        senItemp->v3fatalSrc("Unknown edge type");
        return {nullptr, false};
    }  // LCOV_EXCL_STOP
}

std::pair<AstNodeExpr*, bool> SenExprBuilder::build(const AstSenItem* senItemp) {
    auto term = createTerm(senItemp);
    if (AstNodeExpr* const condp = senItemp->condp()) {
        term.first
            = new AstAnd{senItemp->fileline(), guardExpr(condp->cloneTreePure(false)), term.first};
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
    if (!hasNullableBase(exprp)) return exprp;
    FileLine* const flp = exprp->fileline();
    AstVarScope* const valuep = createTemp(exprp);
    AstNodeStmt* const stmtsp = new AstAssign{flp, new AstVarRef{flp, valuep, VAccess::WRITE},
                                              new AstConst{flp, AstConst::BitFalse{}}};
    AstNode::addNext<AstNodeStmt, AstNodeStmt>(
        stmtsp, guardStmt(new AstAssign{flp, new AstVarRef{flp, valuep, VAccess::WRITE}, exprp}));
    return new AstExprStmt{flp, stmtsp, new AstVarRef{flp, valuep, VAccess::READ}};
}

SenExprBuilder::Results SenExprBuilder::getResultsAndClearUpdates() {
    m_hasPreUpdate.clear();
    m_hasPostUpdate.clear();
    Results ans = std::move(m_results);
    m_results = {};
    return ans;
}

SenExprBuilder::Results SenExprBuilder::getAndClearResults() {
    m_curr.clear();
    m_prev.clear();
    m_hasPreUpdate.clear();
    m_hasPostUpdate.clear();
    return std::move(m_results);
}
