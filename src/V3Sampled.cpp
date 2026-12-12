// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Removal of SAMPLED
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
// V3Sampled's Transformations:
//
// Top Scope:
//   Replace each variable reference under SAMPLED with a new variable.
//   Capture whole-signal force reads by value, before sampling their children.
//   Capture member reads through a virtual interface by value, kept while a handle is null.
//   Assign the new variables in the 'sample' eval function.
//   Remove SAMPLED.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Sampled.h"

#include "V3Sched.h"
#include "V3SharedTmps.h"

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Clock state, as a visitor of each AstNode

class SampledVisitor final : public VNVisitor {
    // NODE STATE
    //  AstVarScope::user1()  -> AstVarScope*. The VarScope that stores sampled value
    //  AstVarRef::user1()    -> bool. Whether already converted
    const VNUser1InUse m_user1InUse;

    // STATE - across all visitors
    AstCFunc* const m_sampleFuncp;  // The 'sample' eval function assigning the sampled values
    V3SharedTmps m_sampledTmps{"__Vsampled", VVarType::MODULETEMP};  // Sampled variables
    V3SharedTmps m_forceTmps{"__VsampledForce", VVarType::MODULETEMP};  // Sampled force values
    V3SharedTmps m_memberTmps{"__VsampledMember", VVarType::MODULETEMP};  // Sampled 'vif.sig'
    // Expressions sampled whole -> their sampled variable. Keys remain in the tree as, or in,
    // the sampled variables' value expressions.
    std::unordered_map<VNRef<AstNode>, AstVarScope*> m_exprSamples;

    // STATE - for current visit position (use VL_RESTORER)
    AstScope* m_scopep = nullptr;  // Current scope
    bool m_inSampled = false;  // True inside a sampled expression

    // METHODS

    // Create a variable in the current scope, assigned 'valuep' at the start of each evaluation,
    // only while 'condp' holds if given
    AstVarScope* createSampledVar(V3SharedTmps& tmps, AstNodeExpr* valuep, const std::string& name,
                                  AstNodeExpr* condp = nullptr) {
        FileLine* const flp = valuep->fileline();
        AstVarScope* const vscp = tmps.make(flp, m_scopep, valuep->dtypep(), name);
        vscp->varp()->sampled(true);
        AstVarRef* const lhsp = new AstVarRef{flp, vscp, VAccess::WRITE};
        AstNodeStmt* stmtp = new AstAssign{flp, lhsp, valuep};
        if (condp) stmtp = new AstIf{flp, condp, stmtp};
        m_sampleFuncp->addStmtsp(stmtp);
        UINFO(4, "New Sampled: " << vscp);
        return vscp;
    }

    // Replace the expression 'nodep' with a variable holding its sampled value, assigned only
    // while 'condp' holds if given. Equal expressions share the variable.
    void replaceWithSampled(AstNodeExpr* nodep, V3SharedTmps& tmps, AstNodeExpr* condp) {
        const auto pair = m_exprSamples.emplace(*nodep, nullptr);
        AstVarScope*& vscp = pair.first->second;
        FileLine* const flp = nodep->fileline();
        VNRelinker relinker;
        nodep->unlinkFrBack(&relinker);
        if (pair.second) {
            vscp = createSampledVar(tmps, nodep, "", condp);
        } else {
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
            if (condp) VL_DO_DANGLING(condp->deleteTree(), condp);
        }
        AstVarRef* const refp = new AstVarRef{flp, vscp, VAccess::READ};
        refp->user1SetOnce();
        relinker.relink(refp);
    }
    // Whether every handle 'memberp' is read through is set: the virtual interface, and the
    // class handles and virtual interfaces it is selected from
    static AstNodeExpr* newHandlesSetp(const AstMemberRef* memberp) {
        AstNodeExpr* condp = nullptr;
        AstNodeExpr* fromp = memberp->fromp();
        while (fromp) {
            const AstNodeDType* const dtypep = fromp->dtypep()->skipRefp();
            const AstIfaceRefDType* const ifaceDtypep = VN_CAST(dtypep, IfaceRefDType);
            if (VN_IS(dtypep, ClassRefDType) || (ifaceDtypep && ifaceDtypep->isVirtual())) {
                FileLine* const flp = fromp->fileline();
                AstNodeExpr* const setp = new AstNeq{flp, fromp->cloneTreePure(false),
                                                     new AstConst{flp, AstConst::Null{}}};
                // Outer handles are tested first, so a null one stops the test
                condp = condp ? new AstLogAnd{flp, setp, condp} : setp;
            }
            if (const AstMemberRef* const refp = VN_CAST(fromp, MemberRef)) {
                fromp = refp->fromp();
            } else if (const AstNodeSel* const selp = VN_CAST(fromp, NodeSel)) {
                fromp = selp->fromp();
            } else {
                fromp = nullptr;
            }
        }
        return condp;
    }

    // VISITORS
    void visit(AstScope* nodep) override {
        VL_RESTORER(m_scopep);
        m_scopep = nodep;
        iterateChildren(nodep);
    }
    void visit(AstSampled* nodep) override {
        {
            VL_RESTORER(m_inSampled);
            m_inSampled = true;
            iterateChildren(nodep);
        }
        nodep->replaceWith(nodep->exprp()->unlinkFrBack());
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }
    void visit(AstMemberRef* nodep) override {
        const AstIfaceRefDType* const dtypep
            = VN_CAST(nodep->fromp()->dtypep()->skipRefp(), IfaceRefDType);
        if (!m_inSampled || !dtypep || !dtypep->isVirtual()) {
            iterateChildren(nodep);
            return;
        }
        // A member read through a virtual interface, sampled whole by V3Assert: the handles
        // select the member, so the whole read takes its value at the start of the evaluation.
        // While a handle is null, the variable keeps its last value.
        replaceWithSampled(nodep, m_memberTmps, newHandlesSetp(nodep));
    }
    void visit(AstCMethodHard* nodep) override {
        if (!m_inSampled || nodep->method() != VCMethod::FORCE_READ) {
            iterateChildren(nodep);
            return;
        }
        // Force vectors hold pointers to live RHS shadows. Copying the vector and base
        // separately would let later writes change the sampled value (IEEE 1800-2023 16.5.1).
        // Whole-signal reads have no user expressions to evaluate at the point of use.
        replaceWithSampled(nodep, m_forceTmps, nullptr);
    }
    void visit(AstVarRef* nodep) override {
        iterateChildren(nodep);
        if (m_inSampled && !nodep->user1SetOnce()) {
            UASSERT_OBJ(nodep->access().isReadOnly(), nodep, "Should have failed in V3Access");
            AstVarScope* const vscp = nodep->varScopep();
            if (!vscp->user1p()) {
                AstVarRef* const valuep = new AstVarRef{vscp->fileline(), vscp, VAccess::READ};
                vscp->user1p(createSampledVar(m_sampledTmps, valuep, vscp->varp()->name()));
            }
            AstVarScope* const sampledp = VN_AS(vscp->user1p(), VarScope);
            AstNode* const newp = new AstVarRef{nodep->fileline(), sampledp, VAccess::READ};
            newp->user1SetOnce();  // Don't sample this one
            nodep->replaceWith(newp);
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
        }
    }

    //--------------------
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit SampledVisitor(AstNetlist* netlistp)
        : m_sampleFuncp{netlistp->evalFuncp(VEval::SAMPLE)} {
        iterate(netlistp);
        V3Sched::util::splitCheck(m_sampleFuncp);
    }
    ~SampledVisitor() override = default;
};

//######################################################################
// Sampled class functions

void V3Sampled::sampledAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    { SampledVisitor{nodep}; }  // Destruct before checking
    V3Global::dumpCheckGlobalTree("sampled", 0, dumpTreeEitherLevel() >= 3);
}
