// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Generate C language constructors and AstCReset nodes.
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
// V3CCtors's Transformations:
//      Iterates over all modules and
//      for all AstVar, create a creates a AstCReset node in an _ctor_var_reset AstCFunc.
//      for all AstCoverDecl, move the declaration into a _configure_coverage AstCFunc.
//      For each variable that needs reset, add a AstCReset node.
//
//      For primary inputs, add _eval_debug_assertions.
//
//      This transformation honors outputSplitCFuncs.
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3CCtors.h"

#include "V3EmitCBase.h"
#include "V3MemberMap.h"
#include "V3Stats.h"

#include <list>

VL_DEFINE_DEBUG_FUNCTIONS;

class VCtorType final {
public:
    enum en : uint8_t { MODULE, CLASS, COVERAGE };

private:
    const enum en m_e;

public:
    // cppcheck-suppress noExplicitConstructor
    constexpr VCtorType(en _e)
        : m_e{_e} {}
    bool isClass() const { return m_e == CLASS; }
    bool isCoverage() const { return m_e == COVERAGE; }
};

class V3CCtorsBuilder final {
    AstNodeModule* const m_modp;  // Current module/class
    const string m_basename;  // Prefix for generated function names
    const VCtorType m_type;  // What kind of constructor are we creating
    std::list<AstCFunc*> m_newFunctions;  // Created functions, latest is at back
    int m_numStmts = 0;  // Number of statements output

    AstCFunc* makeNewFunc() {
        const int funcNum = m_newFunctions.size();
        const string funcName = m_basename + "_" + cvtToStr(funcNum);
        AstCFunc* const funcp = new AstCFunc{m_modp->fileline(), funcName, nullptr, "void"};
        funcp->isStatic(false);
        funcp->isLoose(!m_type.isClass());
        funcp->keepIfEmpty(true);  // TODO relax
        funcp->declPrivate(true);
        funcp->slow(!m_type.isClass());  // Only classes construct on fast path
        if (!m_type.isCoverage()) m_modp->ctorVarReset(true);
        string preventUnusedStmt;
        if (m_type.isClass()) {
            funcp->argTypes(EmitCUtil::symClassVar());
            preventUnusedStmt = "(void)vlSymsp;  // Prevent unused variable warning";
        } else if (m_type.isCoverage()) {
            funcp->argTypes("bool first");
            preventUnusedStmt = "(void)first;  // Prevent unused variable warning";
        }
        if (!preventUnusedStmt.empty()) {
            funcp->addStmtsp(new AstCStmt{m_modp->fileline(), preventUnusedStmt});
        }
        m_modp->addStmtsp(funcp);
        m_numStmts = 0;
        return funcp;
    }

public:
    void add(AstNodeStmt* nodep) {
        if (m_newFunctions.empty()) m_newFunctions.push_back(makeNewFunc());
        if (v3Global.opt.outputSplitCFuncs() && m_numStmts > v3Global.opt.outputSplitCFuncs()) {
            m_newFunctions.push_back(makeNewFunc());
        }
        m_newFunctions.back()->addStmtsp(nodep);
        m_numStmts += 1;
    }

    V3CCtorsBuilder(AstNodeModule* nodep, const string& basename, VCtorType type)
        : m_modp{nodep}
        , m_basename{basename}
        , m_type{type} {
        // Expect coverage function to always exist, so must always create at least one.
        if (m_type.isCoverage()) m_newFunctions.push_back(makeNewFunc());
    }

    ~V3CCtorsBuilder() {
        if (m_newFunctions.size() == 0) {
        } else if (m_newFunctions.size() == 1) {
            // No split was necessary, rename the one function to the basename
            m_newFunctions.front()->name(m_basename);
        } else {
            // Split was necessary, create root function and call all others from that
            AstCFunc* const rootFuncp = makeNewFunc();
            rootFuncp->name(m_basename);
            for (AstCFunc* const funcp : m_newFunctions) {
                AstCCall* const callp = new AstCCall{m_modp->fileline(), funcp};
                callp->dtypeSetVoid();
                if (m_type.isClass()) {
                    callp->argTypes("vlSymsp");
                } else {
                    if (m_type.isCoverage()) callp->argTypes("first");
                    callp->selfPointer(VSelfPointerText{VSelfPointerText::This{}});
                }
                rootFuncp->addStmtsp(callp->makeStmt());
            }
        }
    }

private:
    VL_UNCOPYABLE(V3CCtorsBuilder);
};

//######################################################################

// Link state, as a visitor of each AstNode

class CCtorsVisitor final : public VNVisitor {
    // NODE STATE
    //  AstClass::user1    -> bool: object of that class is instantiated
    const VNUser1InUse user1InUse;

    // STATE - for current visit position (use VL_RESTORER)
    AstNodeModule* m_modp = nullptr;  // Current module
    AstCFunc* m_cfuncp = nullptr;  // Current function
    V3CCtorsBuilder* m_varResetp = nullptr;  // Builder of _ctor_var_reset
    std::map<AstCStmt*, const AstNodeModule*> m_ctorCalls;  // Calls to _ctor_var_reset
    VMemberMap m_memberMap;  // Finds members of classes
    VDouble0 m_statUninstCtorsDeleted;  // Statistic, uninstantiated class constructors deleted
    VDouble0 m_statUninstDtorsNotCreated;  // Statistic, uninstantiated class dtors not created

    // METHODS
    static void insertSc(AstCFunc* cfuncp, const AstNodeModule* modp, VSystemCSectionType type) {
        const auto txtAndFlp = EmitCBaseVisitorConst::scSection(modp, type);
        if (txtAndFlp.first.empty()) return;
        // Use an AstCStmtUser as this is from user input
        AstCStmtUser* const cstmtp = new AstCStmtUser{txtAndFlp.second};
        cstmtp->add(txtAndFlp.first);
        cfuncp->addStmtsp(cstmtp);
    }
    static AstAssign* newResetp(AstVar* varp) {
        FileLine* const flp = varp->fileline();
        return new AstAssign{flp, new AstVarRef{flp, varp, VAccess::WRITE},
                             new AstCReset{flp, varp, true}};
    }
    // Marks class and all of its parent classes as instantiated
    static void markInstantiated(AstClass* const classp) {
        if (classp->user1SetOnce()) return;
        for (const AstClassExtends* const extp : classp->extendspList()) {
            markInstantiated(extp->classp());
        }
    }
    void makeClone(AstClass* classp) {
        if (classp->isVirtual()) return;
        using EmbeddedCovergroupVar = std::pair<const AstClass*, const AstVar*>;
        std::vector<EmbeddedCovergroupVar> embeddedCovergroupVars;
        const auto hasEnclosingBackPointer = [](const AstClass* covergroupp) {
            return covergroupp->existsMember([](const AstClass*, const AstVar* const varp) {
                const AstClassRefDType* const refp
                    = VN_CAST(varp->dtypep()->skipRefp(), ClassRefDType);
                return refp && refp->rawPointer();
            });
        };
        classp->foreachMember([&](AstClass* const memberClassp, AstVar* const varp) {
            const AstClassRefDType* const refp
                = VN_CAST(varp->dtypep()->skipRefp(), ClassRefDType);
            if (refp && refp->classp()->isCovergroup()
                && hasEnclosingBackPointer(refp->classp())) {
                embeddedCovergroupVars.emplace_back(memberClassp, varp);
            }
        });
        FileLine* const flp = classp->fileline();
        AstCFunc* const funcp = new AstCFunc{flp, "clone", nullptr, "VlClass*"};
        funcp->isConst(true);
        funcp->isStatic(false);
        funcp->protect(false);
        funcp->slow(false);
        AstClassRefDType* const classPointerDtypep = new AstClassRefDType{flp, classp, nullptr};
        classPointerDtypep->rawPointer(true);
        v3Global.rootp()->typeTablep()->addTypesp(classPointerDtypep);
        AstVar* const cloneVarp
            = new AstVar{flp, VVarType::STMTTEMP, "__Vclonep", classPointerDtypep};
        funcp->addVarsp(cloneVarp);
        AstCExpr* const copyCtorp
            = new AstCExpr{flp, "new " + EmitCUtil::prefixNameProtect(classp) + "(*this)"};
        copyCtorp->dtypep(classPointerDtypep);
        funcp->addStmtsp(
            new AstAssign{flp, new AstVarRef{flp, cloneVarp, VAccess::WRITE}, copyCtorp});
        if (classp->hasRandVarsUpdate()) {
            const string updateName = "__VnoInFunc___VupdateRandVars";
            AstCFunc* const updatep = VN_AS(m_memberMap.findMember(classp, updateName), CFunc);
            UASSERT_OBJ(updatep, classp, "Missing updateRandVars method");
            AstCMethodCall* const callp
                = new AstCMethodCall{flp, new AstVarRef{flp, cloneVarp, VAccess::READ}, updatep};
            callp->dtypeSetVoid();
            funcp->addStmtsp(callp->makeStmt());
        }
        for (const EmbeddedCovergroupVar& item : embeddedCovergroupVars) {
            AstCStmt* const stmtp = new AstCStmt{flp};
            stmtp->add(new AstVarRef{flp, cloneVarp, VAccess::READ});
            stmtp->add("->" + EmitCUtil::prefixNameProtect(item.first)
                       + "::" + item.second->nameProtect() + " = VlNull{};");
            funcp->addStmtsp(stmtp);
        }
        funcp->addStmtsp(new AstCReturn{flp, new AstVarRef{flp, cloneVarp, VAccess::READ}});
        classp->addMembersp(funcp);
    }

    // VISITORS
    void visit(AstNodeModule* nodep) override {
        if (nodep->isConstPool()) return;  // Special emit rules
        if (const AstClass* const classp = VN_CAST(nodep, Class)) {
            // Interface class may only have pure virtuals and params which do not need cctor reset
            if (classp->isInterfaceClass()) return;
        }
        VL_RESTORER(m_modp);
        VL_RESTORER(m_varResetp);
        m_modp = nodep;
        V3CCtorsBuilder var_reset{nodep, "_ctor_var_reset",
                                  VN_IS(nodep, Class) ? VCtorType::CLASS : VCtorType::MODULE};
        // cppcheck-suppress danglingLifetime
        m_varResetp = &var_reset;
        iterateChildren(nodep);

        if (v3Global.opt.coverage()) {
            V3CCtorsBuilder configure_coverage{nodep, "_configure_coverage", VCtorType::COVERAGE};
            for (AstNode* const np : nodep->stmtspList()) {
                if (AstNodeCoverDecl* const coverp = VN_CAST(np, NodeCoverDecl)) {
                    // ... else we don't have a static VlSym to be able to coverage insert
                    UASSERT_OBJ(!VN_IS(nodep, Class), coverp,
                                "NodeCoverDecl should be in class's package, not class itself");
                    configure_coverage.add(new AstCoverInsert{coverp->fileline(), coverp});
                }
            }
        }

        // Destructor is not needed if a class object is never instantiated
        AstClass* const classp = VN_CAST(nodep, Class);
        if (classp && classp->user1()) {
            AstCFunc* const funcp = new AstCFunc{classp->fileline(), "~", nullptr, ""};
            funcp->isDestructor(true);
            funcp->isStatic(false);
            // If can be referred to by base pointer, need virtual delete
            funcp->isVirtual(classp->isExtended());
            funcp->slow(false);
            insertSc(funcp, classp, VSystemCSectionType::DTOR);
            classp->addMembersp(funcp);
            makeClone(classp);
        } else if (classp) {
            ++m_statUninstDtorsNotCreated;
        }
    }

    void visit(AstCFunc* nodep) override {
        // Constructor is not needed if a class object is never instantiated
        if (VN_IS(m_modp, Class) && nodep->isConstructor() && !m_modp->user1()) {
            ++m_statUninstCtorsDeleted;
            VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
            return;
        }
        VL_RESTORER(m_varResetp);
        VL_RESTORER(m_cfuncp);
        m_varResetp = nullptr;
        m_cfuncp = nodep;
        // Arguments are not reset, locals are reset at the start of the body
        AstAssign* resetsp = nullptr;
        for (AstVar* const varp : nodep->varspList()) {
            if (varp->needsCReset()) resetsp = AstNode::addNext(resetsp, newResetp(varp));
        }
        if (resetsp) nodep->prependStmtsp(resetsp);
        iterateAndNextNull(nodep->stmtsp());
        if (nodep->name() == "new") insertSc(nodep, m_modp, VSystemCSectionType::CTOR);
    }
    void visit(AstCLocalScope* nodep) override {
        // Locals are reset at the start of the scope
        AstAssign* resetsp = nullptr;
        for (AstVar* const varp : nodep->varspList()) {
            if (varp->needsCReset()) resetsp = AstNode::addNext(resetsp, newResetp(varp));
        }
        if (resetsp) nodep->prependStmtsp(resetsp);
        iterateAndNextNull(nodep->stmtsp());
    }
    void visit(AstCStmt* nodep) override {
        if (nodep->stmtType() == VCStmtType::CTOR_VAR_RESET_CALL) {
            UASSERT_OBJ(m_modp, nodep, "ctor_var_reset call not under module");
            m_ctorCalls.emplace(nodep, m_modp);
        }
        iterateChildren(nodep);
    }
    void visit(AstVar* nodep) override {
        // Members of never-instantiated classes are never reset
        if (VN_IS(m_modp, Class) && !m_modp->user1()) return;
        if (nodep->needsCReset()) {
            AstAssign* const crstp = newResetp(nodep);
            if (m_varResetp) {
                m_varResetp->add(crstp);
            } else if (m_cfuncp) {
                nodep->addNextHere(crstp);
            } else {
                nodep->v3fatalSrc("Var needs CReset but nowhere to place it");
            }
        }
    }

    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit CCtorsVisitor(AstNode* nodep) {
        // Mark each used class as instantiated, to not generate unnecessary ctors and dtors
        nodep->foreach([](const AstCNew* cnewp) {
            const AstClassRefDType* const refp
                = VN_CAST(cnewp->dtypep()->skipRefp(), ClassRefDType);
            if (refp) markInstantiated(refp->classp());
        });
        iterate(nodep);
    }
    ~CCtorsVisitor() override {
        // Remove CStmts to ctor_var_resets that are no longer needed
        for (auto& itr : m_ctorCalls) {
            AstCStmt* const nodep = itr.first;
            const AstNodeModule* const modp = itr.second;
            if (!modp->ctorVarReset()) VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        }
        V3Stats::addStat("Optimizations, CCtors, Uninstantiated class constructors deleted",
                         m_statUninstCtorsDeleted);
        V3Stats::addStat("Optimizations, CCtors, Uninstantiated class destructors not created",
                         m_statUninstDtorsNotCreated);
    }
};

//######################################################################

void V3CCtors::evalAsserts() {
    AstNodeModule* const modp = v3Global.rootp()->modulesp();  // Top module wrapper
    AstCFunc* const funcp
        = new AstCFunc{modp->fileline(), "_eval_debug_assertions", nullptr, "void"};
    funcp->declPrivate(true);
    funcp->isStatic(false);
    funcp->isLoose(true);
    funcp->keepIfEmpty(true);
    funcp->slow(false);
    funcp->ifdef("VL_DEBUG");
    modp->addStmtsp(funcp);
    for (AstNode* const np : modp->stmtspList()) {
        if (AstVar* const varp = VN_CAST(np, Var)) {
            if (varp->isPrimaryInish() && !varp->isSc()) {
                if (const AstBasicDType* const basicp
                    = VN_CAST(varp->dtypeSkipRefp(), BasicDType)) {
                    const int storedWidth = basicp->widthAlignBytes() * 8;
                    const int lastWordWidth = varp->width() % storedWidth;
                    if (lastWordWidth != 0) {
                        // if (signal & CONST(upper_non_clean_mask)) { fail; }
                        AstVarRef* const vrefp
                            = new AstVarRef{varp->fileline(), varp, VAccess::READ};
                        vrefp->selfPointer(VSelfPointerText{VSelfPointerText::This{}});
                        AstNodeExpr* newp = vrefp;
                        if (varp->isWide()) {
                            newp = new AstWordSel{
                                varp->fileline(), newp,
                                new AstConst(varp->fileline(), varp->widthWords() - 1)};
                        }
                        const uint64_t value = VL_MASK_Q(storedWidth) & ~VL_MASK_Q(lastWordWidth);
                        newp = new AstAnd{varp->fileline(), newp,
                                          new AstConst(varp->fileline(), AstConst::WidthedValue{},
                                                       storedWidth, value)};
                        AstIf* const ifp = new AstIf{
                            varp->fileline(), newp,
                            new AstCStmt{varp->fileline(), "Verilated::overWidthError(\""
                                                               + varp->prettyName() + "\");"}};
                        ifp->branchPred(VBranchPred::BP_UNLIKELY);
                        funcp->addStmtsp(ifp);
                    }
                }
            }
        }
    }
}

void V3CCtors::cctorsAll() {
    UINFO(2, __FUNCTION__ << ":");
    evalAsserts();
    { CCtorsVisitor{v3Global.rootp()}; }
    V3Global::dumpCheckGlobalTree("cctors", 0, dumpTreeEitherLevel() >= 3);
}
