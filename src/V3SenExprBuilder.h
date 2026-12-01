// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Builder for sensitivity checking expressions.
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

#ifndef VERILATOR_V3SENEXPRBUILDER_H_
#define VERILATOR_V3SENEXPRBUILDER_H_

#include "config_build.h"
#include "verilatedos.h"

#include "V3Ast.h"
#include "V3UniqueNames.h"

//######################################################################
// SenExprBuilder constructs the expressions used to compute if an
// AstSenTree have triggered

class SenExprBuilder final {
public:
    // TYPES
    struct Results final {
        std::vector<AstNodeStmt*> m_inits;  // Initialization statements for previous values
        std::vector<AstNodeStmt*> m_preUpdates;  // Pre update assignments
        std::vector<AstNodeStmt*> m_postUpdates;  // Post update assignments
        // Aliases of destructive post updates (for example event clearFired) that may need
        // to run once before entering a fresh dynamic wait loop.
        std::vector<AstNodeStmt*> m_destructivePostUpdates;
        std::vector<AstVar*> m_vars;  // Created temporary variables
    };

private:
    // STATE
    AstScope* const m_scopep;  // The scope

    Results m_results;  // The builder result

    std::unordered_map<VNRef<AstNode>, AstVarScope*> m_prev;  // The 'previous value' signals
    std::unordered_map<VNRef<AstNode>, AstVarScope*> m_curr;  // The 'current value' signals
    std::unordered_map<VNRef<AstNode>, AstVarScope*>
        m_currValid;  // Validity flag for guarded ExprStmts
    std::unordered_set<VNRef<AstNode>> m_hasPreUpdate;  // Whether the given sen expression already
                                                        // has an update statement in m_preUpdates
    std::unordered_set<VNRef<AstNode>> m_hasPostUpdate;  // Likewise for m_postUpdates

    V3UniqueNames m_prevNames{"__Vtrigprevexpr"};  // For generating unique temporary names

    static bool isSupportedDType(AstNodeDType* dtypep) {
        dtypep = dtypep->skipRefp();
        if (VN_IS(dtypep, BasicDType)) return true;
        if (VN_IS(dtypep, PackArrayDType)) return true;
        if (VN_IS(dtypep, UnpackArrayDType)) return isSupportedDType(dtypep->subDTypep());
        if (VN_IS(dtypep, NodeUOrStructDType)) return true;  // All are packed at the moment
        // Per IEEE, detects reference object pointer changes, not contents of the class changes
        if (VN_IS(dtypep, ClassRefDType)) return true;
        return false;
    }

    static bool isSimpleExpr(const AstNode* const exprp) {
        return exprp->forall([](const AstNode* const nodep) {
            return VN_IS(nodep, Const) || VN_IS(nodep, NodeVarRef) || VN_IS(nodep, Sel)
                   || VN_IS(nodep, NodeSel) || VN_IS(nodep, MemberRef)
                   || VN_IS(nodep, CMethodHard);
        });
    }

    // Whether a reference may be null: a class reference or a virtual interface
    static bool isNullableRef(const AstNodeExpr* const refp) {
        if (!refp->dtypep()) return false;
        const AstNodeDType* const dtypep = refp->dtypep()->skipRefp();
        const AstIfaceRefDType* const ifaceDtypep = VN_CAST(dtypep, IfaceRefDType);
        return VN_IS(dtypep, ClassRefDType) || (ifaceDtypep && ifaceDtypep->isVirtual());
    }

    static AstNodeExpr* combineNullGuards(FileLine* flp, AstNodeExpr* lhsp, AstNodeExpr* rhsp) {
        if (!lhsp) return rhsp;
        if (!rhsp) return lhsp;
        AstNodeExpr* const andp = new AstLogAnd{flp, lhsp, rhsp};
        andp->dtypeSetBit();
        return andp;
    }

    // True if nodep references a lambda argument (AstWith 'item') not bound inside nodep itself.
    static bool usesFreeLambdaArg(const AstNode* nodep,
                                  const std::unordered_set<std::string>& bound = {}) {
        if (!nodep) return false;
        if (const AstWith* const withp = VN_CAST(nodep, With)) {
            std::unordered_set<std::string> innerBound = bound;
            if (withp->indexArgRefp()) innerBound.insert(withp->indexArgRefp()->name());
            if (withp->valueArgRefp()) innerBound.insert(withp->valueArgRefp()->name());
            for (const AstNode* childp = withp->exprp(); childp; childp = childp->nextp()) {
                if (usesFreeLambdaArg(childp, innerBound)) return true;
            }
            return false;
        }
        if (const AstLambdaArgRef* const refp = VN_CAST(nodep, LambdaArgRef)) {
            return bound.find(refp->name()) == bound.end();
        }
        for (const AstNode* const childListp :
             {nodep->op1p(), nodep->op2p(), nodep->op3p(), nodep->op4p()}) {
            for (const AstNode* childp = childListp; childp; childp = childp->nextp()) {
                if (usesFreeLambdaArg(childp, bound)) return true;
            }
        }
        return false;
    }

    static const AstNodeExpr* nullableDerefBase(const AstNode* nodep) {
        const AstNodeExpr* fromp = nullptr;
        if (const AstMemberRef* const memberRefp = VN_CAST(nodep, MemberRef)) {
            fromp = memberRefp->fromp();
        } else if (const AstCMethodCall* const cMethodCallp = VN_CAST(nodep, CMethodCall)) {
            fromp = cMethodCallp->fromp();
        } else if (const AstCMethodHard* const cMethodHardp = VN_CAST(nodep, CMethodHard)) {
            fromp = cMethodHardp->fromp();
        }
        return fromp;
    }

    // Build a short-circuit-aware guard expression that is true iff evaluating nodep will not
    // dereference a null class or virtual-interface reference. Returns nullptr if no nullable
    // dereference exists in nodep.
    static AstNodeExpr* makeNullGuard(FileLine* flp, const AstNode* nodep) {
        if (!nodep || VN_IS(nodep, ExprStmt)) return nullptr;
        if (const AstLogOr* const orp = VN_CAST(nodep, LogOr)) {
            AstNodeExpr* const lGuardp = makeNullGuard(flp, orp->lhsp());
            AstNodeExpr* const rGuardp = makeNullGuard(flp, orp->rhsp());
            if (!rGuardp) return lGuardp;
            if (!orp->lhsp()->isPure() || usesFreeLambdaArg(orp->lhsp())) {
                return combineNullGuards(flp, lGuardp, rGuardp);
            }
            AstNodeExpr* const rhsSafeOrSkip
                = new AstLogOr{flp, orp->lhsp()->cloneTree(false), rGuardp};
            rhsSafeOrSkip->dtypeSetBit();
            return combineNullGuards(flp, lGuardp, rhsSafeOrSkip);
        }
        if (VN_IS(nodep, LogAnd) || VN_IS(nodep, LogIf)) {
            const AstNodeBiop* const biopp = VN_AS(nodep, NodeBiop);
            AstNodeExpr* const lGuardp = makeNullGuard(flp, biopp->lhsp());
            AstNodeExpr* const rGuardp = makeNullGuard(flp, biopp->rhsp());
            if (!rGuardp) return lGuardp;
            if (!biopp->lhsp()->isPure() || usesFreeLambdaArg(biopp->lhsp())) {
                return combineNullGuards(flp, lGuardp, rGuardp);
            }
            AstNodeExpr* const notLhsp = new AstLogNot{flp, biopp->lhsp()->cloneTree(false)};
            notLhsp->dtypeSetBit();
            AstNodeExpr* const rhsSafeOrSkip = new AstLogOr{flp, notLhsp, rGuardp};
            rhsSafeOrSkip->dtypeSetBit();
            return combineNullGuards(flp, lGuardp, rhsSafeOrSkip);
        }
        if (const AstCond* const condp = VN_CAST(nodep, Cond)) {
            AstNodeExpr* const cGuardp = makeNullGuard(flp, condp->condp());
            AstNodeExpr* const tGuardp = makeNullGuard(flp, condp->thenp());
            AstNodeExpr* const eGuardp = makeNullGuard(flp, condp->elsep());
            if (!tGuardp && !eGuardp) return cGuardp;
            if (!condp->condp()->isPure() || usesFreeLambdaArg(condp->condp())) {
                return combineNullGuards(flp, cGuardp, combineNullGuards(flp, tGuardp, eGuardp));
            }
            AstNodeExpr* const thenSafep
                = tGuardp ? tGuardp : new AstConst{flp, AstConst::BitTrue{}};
            AstNodeExpr* const elseSafep
                = eGuardp ? eGuardp : new AstConst{flp, AstConst::BitTrue{}};
            AstNodeExpr* const armGuardp
                = new AstCond{flp, condp->condp()->cloneTree(false), thenSafep, elseSafep};
            armGuardp->dtypeSetBit();
            return combineNullGuards(flp, cGuardp, armGuardp);
        }
        AstNodeExpr* guardp = nullptr;
        const AstNodeExpr* const fromp = nullableDerefBase(nodep);
        // Check an outer receiver (and its nested nullable bases) before dereferencing it or
        // evaluating remaining child expressions. Skip bases that reference a lambda argument
        // (AstWith 'item') so lambda-local variables are never hoisted out of scope.
        if (fromp) {
            guardp = combineNullGuards(flp, guardp, makeNullGuard(flp, fromp));
            if (isNullableRef(fromp) && !usesFreeLambdaArg(fromp)) {
                AstNodeExpr* const nullp = new AstConst{flp, AstConst::Null{}};
                // const_cast safe: cloneTree doesn't modify the source
                AstNodeExpr* const checkp
                    = new AstNeq{flp, const_cast<AstNodeExpr*>(fromp)->cloneTree(false), nullp};
                checkp->dtypeSetBit();
                guardp = combineNullGuards(flp, guardp, checkp);
            }
        }
        for (const AstNode* const childListp :
             {nodep->op1p(), nodep->op2p(), nodep->op3p(), nodep->op4p()}) {
            for (const AstNode* childp = childListp; childp; childp = childp->nextp()) {
                if (childp == fromp) continue;
                guardp = combineNullGuards(flp, guardp, makeNullGuard(flp, childp));
            }
        }
        return guardp;
    }

    // METHODS
    AstVarScope* crateTemp(AstNodeExpr* exprp) {
        // For readability, use the scoped signal name if the trigger is a simple AstVarRef
        string name;
        if (AstVarRef* const refp = VN_CAST(exprp, VarRef)) {
            AstVarScope* const vscp = refp->varScopep();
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

    AstVarScope* createBitTemp(FileLine* flp) {
        AstConst dummy{flp, AstConst::BitFalse{}};
        return crateTemp(&dummy);
    }

    static bool hasExprStmt(const AstNode* nodep) {
        return nodep && nodep->exists([](const AstExprStmt*) { return true; });
    }

    static bool hasNullableDeref(const AstNode* nodep) {
        if (!nodep) return false;
        bool found = false;
        nodep->foreach([&](const AstNode* subp) {
            if (found) return;
            const AstNodeExpr* const fromp = nullableDerefBase(subp);
            if (fromp && isNullableRef(fromp) && !usesFreeLambdaArg(fromp)) found = true;
        });
        return found;
    }

    static bool needsExprStmtGuard(const AstNode* nodep) {
        return hasExprStmt(nodep) && hasNullableDeref(nodep);
    }

    // Wrap a non-ExprStmt expression that contains nullable dereferences in a guarded ExprStmt
    // sharing validp so side-effecting sibling ExprStmts are never cloned or re-evaluated.
    AstNodeExpr* wrapSubExprWithValid(FileLine* flp, AstNodeExpr* exprp, AstVarScope* validp) {
        AstNodeExpr* const guardp = makeNullGuard(flp, exprp);
        if (!guardp) return exprp;
        AstVarScope* const tmpp = crateTemp(exprp);
        AstNodeExpr* const condp
            = combineNullGuards(flp, new AstVarRef{flp, validp, VAccess::READ}, guardp);
        AstNodeStmt* const ifp = new AstIf{
            flp, condp, new AstAssign{flp, new AstVarRef{flp, tmpp, VAccess::WRITE}, exprp},
            new AstAssign{flp, new AstVarRef{flp, validp, VAccess::WRITE},
                          new AstConst{flp, AstConst::BitFalse{}}}};
        return new AstExprStmt{flp, ifp, new AstVarRef{flp, tmpp, VAccess::READ}};
    }

    // Guard statements inside an AstExprStmt against null dereferences, clearing validp on null.
    void guardStmtsInPlace(FileLine* flp, AstNode* stmtsp, AstVarScope* validp) {
        for (AstNode* stmtp = stmtsp; stmtp;) {
            AstNode* const nextp = stmtp->nextp();
            if (AstBegin* const beginp = VN_CAST(stmtp, Begin)) {
                guardStmtsInPlace(flp, beginp->stmtsp(), validp);
            } else if (AstIf* const ifp = VN_CAST(stmtp, If)) {
                guardSubExprWithValid(flp, ifp->condp(), validp);
                guardStmtsInPlace(flp, ifp->thensp(), validp);
                guardStmtsInPlace(flp, ifp->elsesp(), validp);
                AstIf* const guardIfp
                    = new AstIf{flp, new AstVarRef{flp, validp, VAccess::READ}, nullptr};
                ifp->replaceWith(guardIfp);
                guardIfp->addThensp(ifp);
            } else if (AstNodeStmt* const nodeStmtp = VN_CAST(stmtp, NodeStmt)) {
                AstNodeExpr* const stmtGuardp = makeNullGuard(flp, nodeStmtp);
                if (hasExprStmt(nodeStmtp)) {
                    for (AstNode* const childListp : {nodeStmtp->op1p(), nodeStmtp->op2p(),
                                                      nodeStmtp->op3p(), nodeStmtp->op4p()}) {
                        for (AstNode* childp = childListp; childp;) {
                            AstNode* const nextChildp = childp->nextp();
                            guardSubExprWithValid(flp, childp, validp);
                            childp = nextChildp;
                        }
                    }
                }
                AstNodeExpr* const condp = combineNullGuards(
                    flp, new AstVarRef{flp, validp, VAccess::READ}, stmtGuardp);
                AstNodeStmt* const elsep
                    = stmtGuardp ? new AstAssign{flp, new AstVarRef{flp, validp, VAccess::WRITE},
                                                 new AstConst{flp, AstConst::BitFalse{}}}
                                 : nullptr;
                AstIf* const guardIfp = new AstIf{flp, condp, nullptr, elsep};
                nodeStmtp->replaceWith(guardIfp);
                guardIfp->addThensp(nodeStmtp);
            }
            stmtp = nextp;
        }
    }

    void guardCCallArgsWithValid(FileLine* flp, AstNodeCCall* callp, AstVarScope* validp) {
        AstNode* paramNodep = callp->funcp() ? callp->funcp()->argsp() : nullptr;
        for (AstNode* argp = callp->argsp(); argp;) {
            AstNode* const nextArgp = argp->nextp();
            const AstVar* const paramVarp = VN_CAST(paramNodep, Var);
            const bool preserveStorage
                = paramVarp
                  && (paramVarp->isWritable() || paramVarp->isRef() || paramVarp->isConstRef());
            if (!preserveStorage || hasExprStmt(argp)) {
                guardSubExprWithValid(flp, argp, validp);
            }
            argp = nextArgp;
            if (paramNodep) paramNodep = paramNodep->nextp();
        }
    }

    // Guard an expression subtree in place using validp without cloning any AstExprStmt.
    // Returns the resulting node (which may replace nodep when nodep is an unlinked root).
    AstNode* guardSubExprWithValid(FileLine* flp, AstNode* nodep, AstVarScope* validp) {
        if (!nodep) return nullptr;
        if (AstExprStmt* const exprStmtp = VN_CAST(nodep, ExprStmt)) {
            guardStmtsInPlace(flp, exprStmtp->stmtsp(), validp);
            guardSubExprWithValid(flp, exprStmtp->resultp(), validp);
            return exprStmtp;
        }
        if (AstNodeExpr* const exprp = VN_CAST(nodep, NodeExpr)) {
            if (!hasExprStmt(exprp)) {
                if (!hasNullableDeref(exprp)) return exprp;
                if (exprp->backp()) {
                    VNRelinker handle;
                    exprp->unlinkFrBack(&handle);
                    AstNodeExpr* const wrappedp = wrapSubExprWithValid(flp, exprp, validp);
                    handle.relink(wrappedp);
                    return wrappedp;
                }
                return wrapSubExprWithValid(flp, exprp, validp);
            }
            // Non-void dereference whose receiver or argument contains an AstExprStmt:
            // guard children, bind an ExprStmt receiver once, and guard the dereference itself.
            const AstNodeExpr* const fromp = nullableDerefBase(exprp);
            if (fromp && isNullableRef(fromp) && !usesFreeLambdaArg(fromp)
                && !VN_IS(exprp->dtypep()->skipRefp(), VoidDType)) {
                AstNodeExpr* basep = const_cast<AstNodeExpr*>(fromp);
                const bool baseHasExprStmt = hasExprStmt(basep);
                guardSubExprWithValid(flp, basep, validp);
                // Re-read receiver because guarding may have wrapped it in place.
                basep = const_cast<AstNodeExpr*>(nullableDerefBase(exprp));
                AstNodeStmt* preBasep = nullptr;
                if (baseHasExprStmt || hasExprStmt(basep)) {
                    AstVarScope* const baseTmpp = crateTemp(basep);
                    VNRelinker baseHandle;
                    basep->unlinkFrBack(&baseHandle);
                    baseHandle.relink(new AstVarRef{flp, baseTmpp, VAccess::READ});
                    preBasep
                        = new AstAssign{flp, new AstVarRef{flp, baseTmpp, VAccess::WRITE}, basep};
                    basep = new AstVarRef{flp, baseTmpp, VAccess::READ};
                } else {
                    basep = basep->cloneTree(false);
                }
                if (AstNodeCCall* const callp = VN_CAST(exprp, NodeCCall)) {
                    guardCCallArgsWithValid(flp, callp, validp);
                } else {
                    for (AstNode* const childListp :
                         {exprp->op1p(), exprp->op2p(), exprp->op3p(), exprp->op4p()}) {
                        for (AstNode* childp = childListp; childp;) {
                            AstNode* const nextChildp = childp->nextp();
                            if (childp != nullableDerefBase(exprp)) {
                                guardSubExprWithValid(flp, childp, validp);
                            }
                            childp = nextChildp;
                        }
                    }
                }
                AstVarScope* const tmpp = crateTemp(exprp);
                AstNodeExpr* const notNullp
                    = new AstNeq{flp, basep, new AstConst{flp, AstConst::Null{}}};
                notNullp->dtypeSetBit();
                AstNodeExpr* const condp
                    = combineNullGuards(flp, new AstVarRef{flp, validp, VAccess::READ}, notNullp);
                VNRelinker handle;
                const bool linked = exprp->backp() != nullptr;
                if (linked) exprp->unlinkFrBack(&handle);
                AstNodeStmt* const ifp = new AstIf{
                    flp, condp,
                    new AstAssign{flp, new AstVarRef{flp, tmpp, VAccess::WRITE}, exprp},
                    new AstAssign{flp, new AstVarRef{flp, validp, VAccess::WRITE},
                                  new AstConst{flp, AstConst::BitFalse{}}}};
                AstNodeStmt* const stmts = preBasep ? AstNode::addNext(preBasep, ifp) : ifp;
                AstNodeExpr* const wrappedp
                    = new AstExprStmt{flp, stmts, new AstVarRef{flp, tmpp, VAccess::READ}};
                if (linked) handle.relink(wrappedp);
                return wrappedp;
            }
        }
        if (AstNodeCCall* const callp = VN_CAST(nodep, NodeCCall)) {
            guardCCallArgsWithValid(flp, callp, validp);
            for (AstNode* const childListp :
                 {nodep->op1p(), nodep->op2p(), nodep->op3p(), nodep->op4p()}) {
                if (childListp == callp->argsp()) continue;
                for (AstNode* childp = childListp; childp;) {
                    AstNode* const nextChildp = childp->nextp();
                    guardSubExprWithValid(flp, childp, validp);
                    childp = nextChildp;
                }
            }
            return nodep;
        }
        const AstNode* const skipLhsp
            = VN_IS(nodep, NodeAssign) ? VN_AS(nodep, NodeAssign)->lhsp() : nullptr;
        for (AstNode* const childListp :
             {nodep->op1p(), nodep->op2p(), nodep->op3p(), nodep->op4p()}) {
            for (AstNode* childp = childListp; childp;) {
                AstNode* const nextChildp = childp->nextp();
                if (childp != skipLhsp || hasExprStmt(childp)) {
                    guardSubExprWithValid(flp, childp, validp);
                }
                childp = nextChildp;
            }
        }
        return nodep;
    }

    // Guard rootp (an unlinked expression) using validp and return the guarded expression.
    AstNodeExpr* guardRootExprWithValid(FileLine* flp, AstNodeExpr* rootp, AstVarScope* validp) {
        return VN_AS(guardSubExprWithValid(flp, rootp, validp), NodeExpr);
    }

    AstNodeExpr* makeGuardForSen(FileLine* flp, const AstNodeExpr* guardSrcp) const {
        const auto it = m_currValid.find(*const_cast<AstNodeExpr*>(guardSrcp));
        if (it != m_currValid.end()) return new AstVarRef{flp, it->second, VAccess::READ};
        return makeNullGuard(flp, guardSrcp);
    }

    // Helper to wrap a statement with null checks:
    // if (guard) stmt
    AstNodeStmt* wrapStmtWithNullChecks(FileLine* flp, AstNodeStmt* stmtp,
                                        const AstNodeExpr* guardSrcp) const {
        AstNodeExpr* const guardp = makeGuardForSen(flp, guardSrcp);
        return guardp ? new AstIf{flp, guardp, stmtp} : stmtp;
    }

    // Helper to wrap a trigger expression with null checks:
    // guard ? expr : 0
    AstNodeExpr* wrapExprWithNullChecks(FileLine* flp, AstNodeExpr* exprp,
                                        const AstNodeExpr* guardSrcp) const {
        AstNodeExpr* const guardp = makeGuardForSen(flp, guardSrcp);
        if (!guardp) return exprp;
        AstNodeExpr* const falsep = new AstConst{flp, AstConst::BitFalse{}};
        // Don't use AstNullCheck here: it reports a null pointer error, while a
        // trigger with a null base must not fire.
        AstNodeExpr* const condp = new AstCond{flp, guardp, exprp, falsep};
        condp->dtypeSetBit();
        return condp;
    }

    AstNodeExpr* getCurr(AstNodeExpr* exprp) {
        // For simple expressions like varrefs or selects, just use them directly
        if (isSimpleExpr(exprp)) return exprp->cloneTree(false);

        // Create the 'current value' variable
        FileLine* const flp = exprp->fileline();
        auto result = m_curr.emplace(*exprp, nullptr);
        if (result.second) result.first->second = crateTemp(exprp);
        AstVarScope* const currp = result.first->second;

        // Add pre update if it does not exist yet in this round
        if (m_hasPreUpdate.emplace(*currp).second) {
            AstNodeExpr* clonedp = exprp->cloneTree(false);
            if (needsExprStmtGuard(clonedp)) {
                auto vres = m_currValid.emplace(*exprp, nullptr);
                if (vres.second) vres.first->second = createBitTemp(flp);
                AstVarScope* const validp = vres.first->second;
                clonedp = guardRootExprWithValid(flp, clonedp, validp);
                m_results.m_preUpdates.push_back(
                    new AstAssign{flp, new AstVarRef{flp, validp, VAccess::WRITE},
                                  new AstConst{flp, AstConst::BitTrue{}}});
                m_results.m_preUpdates.push_back(
                    new AstAssign{flp, new AstVarRef{flp, currp, VAccess::WRITE}, clonedp});
            } else {
                AstNodeStmt* assignp
                    = new AstAssign{flp, new AstVarRef{flp, currp, VAccess::WRITE}, clonedp};
                if (AstNodeExpr* const guardp = makeNullGuard(flp, exprp)) {
                    assignp = new AstIf{flp, guardp, assignp};
                }
                m_results.m_preUpdates.push_back(assignp);
            }
        }
        return new AstVarRef{flp, currp, VAccess::READ};
    }

    AstVarScope* getPrev(AstNodeExpr* exprp) {
        FileLine* const flp = exprp->fileline();
        const auto rdCurr = [this, exprp]() { return getCurr(exprp); };

        AstNode* scopeExprp = exprp;
        if (AstVarRef* const refp = VN_CAST(exprp, VarRef)) scopeExprp = refp->varScopep();
        // Create the 'previous value' variable
        const auto pair = m_prev.emplace(*scopeExprp, nullptr);
        if (pair.second) {
            AstVarScope* const prevp = crateTemp(exprp);
            pair.first->second = prevp;
            // Add the initializer init (guarded if through a nullable reference)
            AstNodeExpr* clonedp = exprp->cloneTree(false);
            if (needsExprStmtGuard(clonedp)) {
                AstVarScope* const initValidp = createBitTemp(flp);
                AstVarScope* const initTmpp = crateTemp(exprp);
                clonedp = guardRootExprWithValid(flp, clonedp, initValidp);
                m_results.m_inits.push_back(
                    new AstAssign{flp, new AstVarRef{flp, initValidp, VAccess::WRITE},
                                  new AstConst{flp, AstConst::BitTrue{}}});
                m_results.m_inits.push_back(
                    new AstAssign{flp, new AstVarRef{flp, initTmpp, VAccess::WRITE}, clonedp});
                m_results.m_inits.push_back(
                    new AstIf{flp, new AstVarRef{flp, initValidp, VAccess::READ},
                              new AstAssign{flp, new AstVarRef{flp, prevp, VAccess::WRITE},
                                            new AstVarRef{flp, initTmpp, VAccess::READ}}});
            } else {
                AstNodeStmt* initp
                    = new AstAssign{flp, new AstVarRef{flp, prevp, VAccess::WRITE}, clonedp};
                if (AstNodeExpr* const guardp = makeNullGuard(flp, exprp)) {
                    initp = new AstIf{flp, guardp, initp};
                }
                m_results.m_inits.push_back(initp);
            }
        }

        AstVarScope* const prevp = pair.first->second;

        const auto wrPrev = [=]() { return new AstVarRef{flp, prevp, VAccess::WRITE}; };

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
                    wrapStmtWithNullChecks(flp, cmhp->makeStmt(), exprp));
            } else {
                m_results.m_postUpdates.push_back(
                    wrapStmtWithNullChecks(flp, new AstAssign{flp, wrPrev(), rdCurr()}, exprp));
            }
        }

        return prevp;
    }

    std::pair<AstNodeExpr*, bool> createTerm(const AstSenItem* senItemp) {
        FileLine* const flp = senItemp->fileline();
        AstNodeExpr* const senp = senItemp->sensp();

        const auto currp = [this, senp]() { return getCurr(senp); };
        const auto prevp
            = [this, flp, senp]() { return new AstVarRef{flp, getPrev(senp), VAccess::READ}; };
        const auto lsb = [=](AstNodeExpr* opp) { return new AstSel{flp, opp, 0, 1}; };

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
                return {wrapExprWithNullChecks(flp, resultp, senp), fireAtInit};
            }
            return {wrapExprWithNullChecks(flp, new AstNeq{flp, currp(), prevp()}, senp),
                    fireAtInit};
        }
        case VEdgeType::ET_BOTHEDGE:  //
            return {wrapExprWithNullChecks(flp, lsb(new AstXor{flp, currp(), prevp()}), senp),
                    false};
        case VEdgeType::ET_POSEDGE:  //
            return {wrapExprWithNullChecks(
                        flp, lsb(new AstAnd{flp, currp(), new AstNot{flp, prevp()}}), senp),
                    false};
        case VEdgeType::ET_NEGEDGE:  //
            return {wrapExprWithNullChecks(
                        flp, lsb(new AstAnd{flp, new AstNot{flp, currp()}, prevp()}), senp),
                    false};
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
            AstNodeStmt* const clearStmtp = wrapStmtWithNullChecks(flp, clearp->makeStmt(), senp);
            m_results.m_postUpdates.push_back(clearStmtp);
            m_results.m_destructivePostUpdates.push_back(clearStmtp);

            // Get 'fired' state
            AstCMethodHard* const callp
                = new AstCMethodHard{flp, currp(), VCMethod::EVENT_IS_FIRED};
            callp->dtypeSetBit();
            AstNodeExpr* const firedp = wrapExprWithNullChecks(flp, callp, senp);
            // Do not trigger user named-event processes after $finish.
            AstNodeExpr* const notFinishp
                = new AstCExpr{flp,
                               "VL_LIKELY(!vlSymsp->_vm_contextp__->gotFinish() && "
                               "!vlSymsp->_vm_contextp__->finishPending())",
                               1};
            return {new AstLogAnd{flp, notFinishp, firedp}, false};
        }
        case VEdgeType::ET_TRUE:  //
            return {wrapExprWithNullChecks(flp, currp(), senp), false};
        default:  // LCOV_EXCL_START
            senItemp->v3fatalSrc("Unknown edge type");
            return {nullptr, false};
        }  // LCOV_EXCL_STOP
    }

public:
    // Returns the expression computing the trigger, and a bool indicating that
    // this trigger should be fired on the first evaluation (at initialization)
    std::pair<AstNodeExpr*, bool> build(const AstSenItem* senItemp) {
        auto term = createTerm(senItemp);
        if (AstNodeExpr* const condp = senItemp->condp()) {
            term.first = new AstAnd{senItemp->fileline(), condp->cloneTreePure(false), term.first};
        }
        return term;
    }

    // Like above, but for a whole SenTree
    std::pair<AstNodeExpr*, bool> build(const AstSenTree* senTreep) {
        FileLine* const flp = senTreep->fileline();
        AstNodeExpr* resultp = nullptr;
        bool firedAtInitialization = false;
        for (AstSenItem* const senItemp : senTreep->sensespList()) {
            const auto& pair = build(senItemp);
            if (AstNodeExpr* termp = pair.first) {
                resultp = resultp ? new AstOr{flp, resultp, termp} : termp;
                firedAtInitialization |= pair.second;
            }
        }
        return {resultp, firedAtInitialization};
    }

    // Guard an expression against nullable bases, for consumers that evaluate it
    // outside the trigger update statements.
    AstNodeExpr* guardExpr(AstNodeExpr* exprp) {
        FileLine* const flp = exprp->fileline();
        if (!needsExprStmtGuard(exprp)) return wrapExprWithNullChecks(flp, exprp, exprp);
        AstVarScope* const validp = createBitTemp(flp);
        exprp = guardRootExprWithValid(flp, exprp, validp);
        AstNodeExpr* const resExprp
            = new AstLogAnd{flp, exprp, new AstVarRef{flp, validp, VAccess::READ}};
        resExprp->dtypeSetBit();
        return new AstExprStmt{flp,
                               new AstAssign{flp, new AstVarRef{flp, validp, VAccess::WRITE},
                                             new AstConst{flp, AstConst::BitTrue{}}},
                               resExprp};
    }

    Results getResultsAndClearUpdates() {
        m_hasPreUpdate.clear();
        m_hasPostUpdate.clear();
        Results ans = std::move(m_results);
        m_results = {};
        return ans;
    }

    Results getAndClearResults() {
        m_curr.clear();
        m_currValid.clear();
        m_prev.clear();
        m_hasPreUpdate.clear();
        m_hasPostUpdate.clear();
        return std::move(m_results);
    }

    // CONSTRUCTOR
    explicit SenExprBuilder(AstScope* scopep)
        : m_scopep{scopep} {}
};

#endif  // Guard
