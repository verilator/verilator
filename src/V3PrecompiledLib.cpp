// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Precompile classes and packages into libraries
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
// Creating a library (--precompiled-create):
//   The library is described to its consumers by "<prefix>.sv", the "header": SystemVerilog
//   prototypes of the library's classes, packages, typedefs and variables, with no bodies.
//   createHeader renders them after elaboration, from a new tree that contains only the
//   declarations of the library, into an AstVFile. finishHeader adds the library's version
//   and runtime flags, which are only known at the end, and V3EmitV writes the file.
//
// Linking against a library (--link):
//   The consumer parses the header, so a container (package, $unit, ...) that it also has in
//   its own sources is present twice: the library's copy and the source copy are "twins".
//   combinePrecompiledLib merges each pair. All members from the library's container are
//   moved over to the source's container. Where both declare the same member, the source's
//   member (loser) is replaced with the library's member (survivor). The library's container
//   is then deleted. Links to losers are repointed to their survivors before losers are freed.
//   MarkPrecompiledVisitor then tags every node from the header with its library index, so later
//   passes are aware it belongs to a precompiled library.
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3PrecompiledLib.h"

#include "V3EmitV.h"

VL_DEFINE_DEBUG_FUNCTIONS;
//######################################################################
// Convert the library's packages and classes into a tree of prototypes only, for the header

class ConvertPrecompiledHeaderVisitor final : public VNVisitorConst {
    // A simple guard to ensure that the scope stack is popped when scope ends
    class ActiveScopesGuard final {
        std::unordered_set<const AstNodeModule*>& m_set;  // The set held by the main visitor
        const AstNodeModule* m_node;  // The node that was inserted
        VL_UNCOPYABLE(ActiveScopesGuard);

    public:
        ActiveScopesGuard(std::unordered_set<const AstNodeModule*>& set, const AstNodeModule* modp)
            : m_set{set}
            , m_node{modp} {
            m_set.emplace(modp);
        }
        ~ActiveScopesGuard() { m_set.erase(m_node); }
    };
    AstTextBlock* m_convertedRootListp = nullptr;
    const VDTypeNameScopes m_scopes;  // Index of the scope declaring each type
    AstNodeModule* m_clonedModp = nullptr;
    AstNodeModule* m_activeClassp = nullptr;

    std::vector<AstNode*> m_ownedp;  // Stand-in nodes that aren't owned by the tree
    std::unordered_map<std::string, AstClass*> m_classStandinp;  // qualified name -> carrier
    std::unordered_map<std::string, AstTypedef*> m_typedefStandinp;  // qualified name -> carrier
    std::unordered_map<std::string, AstVar*> m_varStandinp;  // qualified name -> carrier

    std::unordered_set<const AstNodeModule*> m_activeScopes;  // set of all current nested scopes
    std::unordered_map<const AstVar*, AstNodeExpr*>
        m_constInit;  // map of all constant initialization statements
    std::unordered_map<const AstNodeDType*, const AstTypedef*>
        m_declTypedefp;  // map of all typedef declarations

    const AstNodeModule* declScopep(const AstNode* nodep) const {
        AstNode* outerp = nullptr;
        const bool indexed = m_scopes.outerp(nodep, outerp);
        UASSERT_OBJ(indexed && (!outerp || VN_IS(outerp, NodeModule)), nodep,
                    "Not declared in a package or class");
        return VN_CAST(outerp, NodeModule);
    }
    // Prefix naming package or class 'modp' in SV source, e.g. 'pkg::Cls::', or "" if none,
    string getScopeQualifier(const AstNodeModule* modp) const {
        if (!VN_IS(modp, Package) && !VN_IS(modp, Class)) return "";
        if (modp->isDollarUnit() || m_activeScopes.count(modp)) return "";
        const AstClass* const classp = VN_CAST(modp, Class);
        return getScopeQualifier(declScopep(modp))
               + (classp ? className(classp) : modp->prettyName()) + "::";
    }
    // The header has to be parsed to same internal names as the precompiled library uses
    // If they would be encoded differently (e.g. parameterization), escape encoding with a pragma
    static string spelledName(const AstClass* classp) {
        if (AstNode::encodeName(classp->prettyName()) == classp->name()) {
            return classp->prettyName();
        }
        // An internal name might use `___05F` internally by escaping a `__` in the library. When
        // emitting in v3EmitV with prettyName(), this would be converted back to __. To avoid
        // this, encode all `__` with `___05F`, which will then be converted back when emitting
        return "/*verilator precompiled_internal_name*/ "
               + VString::replaceSubstr(classp->name(), "__", "___05F");
    }
    // Name of 'classp' as source references it: the default specialization keeps the name of
    // its template form (would otherwise clash with the original parameterized class).
    static string className(const AstClass* classp) {
        const bool isDefault = classp->hasParameterList() && classp->name() == classp->origName();
        return spelledName(classp) + (isDefault ? " #()" : "");
    }

    void collectDeclTypedef(AstTypedef* const tdefp) {
        const AstNodeDType* const dtp = tdefp->subDTypep();
        if (!dtp) return;
        // A basic type is shared between unrelated typedefs
        if (VN_IS(dtp, BasicDType)) return;
        // An aliasing typedef ('typedef base_e alias_e') has a reference as its child
        if (VN_IS(tdefp->childDTypep(), RefDType)) return;
        m_declTypedefp.emplace(dtp, tdefp);
    }

    void collectConstInit(AstNodeProcedure* const procp) {
        if (!VN_IS(procp, InitialAutomatic) && !VN_IS(procp, InitialStatic)) return;
        AstNodeAssign* const asgnp = VN_CAST(procp->stmtsp(), NodeAssign);
        if (!asgnp || asgnp->nextp()) return;
        const AstVarRef* const refp = VN_CAST(asgnp->lhsp(), VarRef);
        if (!refp) return;
        const AstVar* const varp = refp->varp();
        UASSERT_OBJ(!varp->isParam(), varp, "Parameter assigned after elaboration");
        // Only a 'const' needs its initializer back
        if (!varp->isConst()) return;
        m_constInit.emplace(varp, asgnp->rhsp());
    }

    void collect(AstNetlist* netlistp) {
        netlistp->foreach([this](AstNode* nodep) {
            if (AstTypedef* const tdefp = VN_CAST(nodep, Typedef)) {
                collectDeclTypedef(tdefp);
            } else if (AstNodeProcedure* const procp = VN_CAST(nodep, NodeProcedure)) {
                collectConstInit(procp);
            }
        });
    }

    void addNode(AstNode* nodep) {
        if (m_clonedModp) {
            m_clonedModp->addStmtsp(nodep);
        } else {
            m_convertedRootListp->add(nodep);
        }
    }

    AstClassRefDType* newClassRef(AstClass* classp) {
        const string name = getScopeQualifier(declScopep(classp)) + className(classp);

        AstClass* targetp = classp;
        if (name != classp->prettyName()) {
            const auto pair = m_classStandinp.emplace(name, nullptr);
            if (pair.second) {
                pair.first->second = new AstClass{classp->fileline(), name, classp->libname()};
                m_ownedp.push_back(pair.first->second);
            }
            targetp = pair.first->second;
        }
        return new AstClassRefDType{classp->fileline(), targetp, nullptr};
    }

    AstRefDType* newTypeRef(const AstTypedef* nodep) {
        const string qualified = getScopeQualifier(declScopep(nodep)) + nodep->prettyName();
        const auto pair = m_typedefStandinp.emplace(qualified, nullptr);
        if (pair.second) {
            AstTypedef* const tdefp = new AstTypedef{nodep->fileline(), qualified, nullptr,
                                                     VFlagChildDType{}, nullptr};
            tdefp->dtypep(nodep->subDTypep());
            m_ownedp.push_back(tdefp);
            pair.first->second = tdefp;
        }
        AstRefDType* const refp = new AstRefDType{nodep->fileline(), qualified};
        refp->typedefp(pair.first->second);
        return refp;
    }

    const AstTypedef* getDeclaringTypedef(const AstNodeDType* nodep) {
        const auto it = m_declTypedefp.find(nodep);
        if (it == m_declTypedefp.end()) return nullptr;
        return it->second;
    }

    AstNodeDType* newDTypeRefOrNull(AstNodeDType* dtp) {
        AstNodeDType* const namedp = dtp->skipRefToEnump();
        if (const AstClassRefDType* const crefp = VN_CAST(namedp, ClassRefDType)) {
            UASSERT_OBJ(crefp->classp(), crefp, "AstClassRefDType not linked");
            return newClassRef(crefp->classp());
        }
        if (const AstTypedef* const tdefp = getDeclaringTypedef(namedp)) return newTypeRef(tdefp);
        return nullptr;
    }

    AstVar* newVarStandinOrNull(const AstVarRef* varrefp) {
        AstVar* varp = varrefp->varp();
        if (varp->isFuncLocal() || varp->isIO()) return nullptr;
        const string qualified
            = getScopeQualifier(varrefp->classOrPackagep()) + varp->prettyName();
        if (qualified == varp->prettyName()) return nullptr;
        const auto pair = m_varStandinp.emplace(qualified, nullptr);
        if (pair.second) {
            pair.first->second
                = new AstVar{varp->fileline(), VVarType::VAR, qualified, varp->dtypep()};
            m_ownedp.push_back(pair.first->second);
        }
        return pair.first->second;
    }

    AstVar* newVar(const AstVar* nodep) {
        AstNodeDType* const dtp = nodep->subDTypep();
        AstVar* newVarp;
        if (AstNodeDType* const refp = newDTypeRefOrNull(dtp)) {
            newVarp = new AstVar{nodep->fileline(), nodep->varType(), nodep->name(),
                                 VFlagChildDType{}, refp};
        } else {
            AstNodeDType* const clonedp = dtp->cloneTree(false);
            retargetNestedDTypes(clonedp);
            newVarp = new AstVar{nodep->fileline(), nodep->varType(), nodep->name(),
                                 VFlagChildDType{}, clonedp};
        }

        newVarp->isHideLocal(nodep->isHideLocal());
        newVarp->isHideProtected(nodep->isHideProtected());
        newVarp->lifetime(nodep->lifetime());
        newVarp->rand(nodep->rand());
        newVarp->isConst(nodep->isConst());
        newVarp->direction(nodep->direction());
        newVarp->declDirection(nodep->declDirection());

        if (AstNode* const valuep = nodep->valuep()) {
            newVarp->valuep(valuep->cloneTree(false));
        } else {
            const auto it = m_constInit.find(nodep);
            if (it != m_constInit.end()) newVarp->valuep(it->second->cloneTree(false));
        }

        newVarp->foreach([this](AstNodeExpr* exprp) {
            if (AstVarRef* refp = VN_CAST(exprp, VarRef)) {
                if (AstVar* const standinp = newVarStandinOrNull(refp)) refp->varp(standinp);
            } else if (AstNodeFTaskRef* refp = VN_CAST(exprp, NodeFTaskRef)) {
                // Add the scope
                if (!refp->taskp() || !refp->dotted().empty()) return;
                refp->name(getScopeQualifier(refp->classOrPackagep()) + refp->prettyName());
            } else if (AstEnumItemRef* refp = VN_CAST(exprp, EnumItemRef)) {
                // V3EmitV names the scope an item has, so it keeps none if not needed
                if (getScopeQualifier(refp->classOrPackagep()).empty()) {
                    refp->classOrPackagep(nullptr);
                }
            }
        });

        return newVarp;
    }
    AstNodeDType* newTypedefDType(const AstTypedef* nodep, AstNodeDType* dtp) {
        AstNodeDType* const namedp = dtp->skipRefToEnump();
        // A class reference is a reference even here: the class names itself, so this
        // declaration aliases it rather than defining it
        if (const AstClassRefDType* const crefp = VN_CAST(namedp, ClassRefDType)) {
            UASSERT_OBJ(crefp->classp(), crefp, "AstClassRefDType not linked");
            return newClassRef(crefp->classp());
        }
        // An alias references whatever declares the type; the declaration expands it
        if (const AstTypedef* const tdefp = getDeclaringTypedef(namedp)) {
            if (tdefp != nodep) return newTypeRef(tdefp);
        }
        AstNodeDType* const clonedp = dtp->cloneTree(false);
        retargetNestedDTypes(clonedp);
        return clonedp;
    }
    void retargetNestedDTypes(AstNodeDType* rootp) {
        rootp->foreach([this](AstNodeDType* subp) {
            if (AstNodeDType* const dtp = subp->virtRefDTypep()) {
                if (AstNodeDType* const refp = newDTypeRefOrNull(dtp)) {
                    m_ownedp.push_back(refp);
                    subp->virtRefDTypep(refp);
                }
            }
            if (AstNodeDType* const dtp = subp->virtRefDType2p()) {
                if (AstNodeDType* const refp = newDTypeRefOrNull(dtp)) {
                    m_ownedp.push_back(refp);
                    subp->virtRefDType2p(refp);
                }
            }
        });
    }

    void forwardDeclareClasses(AstNodeModule* nodep) {
        for (AstNode* stmtp = nodep->stmtsp(); stmtp; stmtp = stmtp->nextp()) {
            AstClass* const classp = VN_CAST(stmtp, Class);
            if (!classp) continue;
            addNode(new AstTypedefFwd{classp->fileline(), spelledName(classp),
                                      classp->isInterfaceClass() ? VFwdType::INTERFACE_CLASS
                                                                 : VFwdType::CLASS});
        }
    }

    void iterateTypesFirst(AstNode* listp) {
        for (AstNode* stmtp = listp; stmtp; stmtp = stmtp->nextp()) {
            if (VN_IS(stmtp, Typedef) || VN_IS(stmtp, TypedefFwd)) iterateConst(stmtp);
        }
        for (AstNode* stmtp = listp; stmtp; stmtp = stmtp->nextp()) {
            if (!VN_IS(stmtp, Typedef) && !VN_IS(stmtp, TypedefFwd)) iterateConst(stmtp);
        }
    }

    void visit(AstPackage* nodep) override {
        if (nodep->isDollarUnit()) {
            // $unit content is added at the root, otherwise emitv will add a package
            forwardDeclareClasses(nodep);
            iterateTypesFirst(nodep->stmtsp());
            return;
        }
        // insert to a guarded set that erases the entry on destruction
        const ActiveScopesGuard guard{m_activeScopes, nodep};
        VL_RESTORER(m_clonedModp);

        // Verilator's own packages are not part of header
        if (nodep->isConstPool()) return;
        AstPackage* const newp
            = new AstPackage{nodep->fileline(), nodep->name(), nodep->libname()};
        m_convertedRootListp->add(newp);
        m_clonedModp = newp;
        forwardDeclareClasses(nodep);
        iterateTypesFirst(nodep->stmtsp());
    }
    void visit(AstClass* nodep) override {
        // insert to a guarded set that erases the entry on destruction
        const ActiveScopesGuard guard{m_activeScopes, nodep};
        VL_RESTORER(m_activeClassp);
        VL_RESTORER(m_clonedModp);
        m_activeClassp = nodep;

        AstClass* const newp
            = new AstClass{nodep->fileline(), spelledName(nodep), nodep->libname()};
        newp->isVirtual(nodep->isVirtual());
        newp->isInterfaceClass(nodep->isInterfaceClass());  // drives verilogKwd()

        // Building by hand instead of using cloneTree() as we need to change the name and scoping
        for (AstClassExtends* extp = nodep->extendsp(); extp;
             extp = VN_AS(extp->nextp(), ClassExtends)) {
            AstClass* const basep = extp->classOrNullp();
            UASSERT_OBJ(basep, extp, "Class extends not linked");

            AstClassRefDType* classRef = newClassRef(basep);
            AstClassExtends* const newExtp
                = new AstClassExtends{extp->fileline(), nullptr, extp->isImplements()};
            newExtp->childDTypep(classRef);
            newp->addExtendsp(newExtp);
        }

        addNode(newp);
        m_clonedModp = newp;
        iterateTypesFirst(nodep->membersp());
    }

    void visit(AstVar* nodep) override {
        if (m_activeClassp && nodep->isGParam()) return;
        AstVar* newVarp = newVar(nodep);
        addNode(newVarp);
    }
    void visit(AstNodeFTask* nodep) override {
        if (!m_activeClassp) return;
        // Built-in methods (IEEE 1800-2023 18.6.1, 18.13.3), regenerated by the consumer
        if (nodep->name() == "randomize" || nodep->name() == "srandom") return;

        // A void function is parsed as an AstTask that is verilogFunction()
        const bool isFunc = nodep->verilogFunction() || VN_IS(nodep, Func);

        AstNodeFTask* newp;
        if (!isFunc) {
            newp = new AstTask{nodep->fileline(), nodep->name()};
        } else if (nodep->isConstructor() || !nodep->fvarp()) {
            newp = new AstFunc{nodep->fileline(), nodep->name()};
        } else {
            AstNodeDType* const rdtp = nodep->fvarp()->subDTypep();
            AstNodeDType* const refp = newDTypeRefOrNull(rdtp);
            newp = refp ? new AstFunc{nodep->fileline(), nodep->name(), VFlagChildDType{}, refp}
                        : new AstFunc{nodep->fileline(), nodep->name(), rdtp};
        }
        newp->isExternProto(true);
        newp->isConstructor(nodep->isConstructor());
        newp->isVirtual(nodep->isVirtual());
        newp->pureVirtual(nodep->pureVirtual());
        newp->isStatic(nodep->isStatic());
        newp->isHideLocal(nodep->isHideLocal());
        newp->isHideProtected(nodep->isHideProtected());

        for (AstNode* const declp : nodep->declspList()) {
            if (declp == nodep->fvarp()) continue;
            const AstVar* const portp = VN_CAST(declp, Var);
            if (portp && portp->isIO()) {
                AstVar* varp = newVar(portp);
                newp->addDeclsp(varp);
            }
        }

        addNode(newp);
    }
    void visit(AstConstraint* nodep) override {
        AstConstraint* const newp = new AstConstraint{nodep->fileline(), nodep->name()};
        newp->isStatic(nodep->isStatic());
        newp->isKwdPure(nodep->isKwdPure());
        newp->baseOverride(nodep->baseOverride());
        addNode(newp);
    }
    void visit(AstTypedef* nodep) override {
        AstTypedef* const newp
            = new AstTypedef{nodep->fileline(), nodep->name(), nullptr, VFlagChildDType{},
                             newTypedefDType(nodep, nodep->subDTypep())};
        newp->isHideLocal(nodep->isHideLocal());
        newp->isHideProtected(nodep->isHideProtected());
        addNode(newp);
    }
    void visit(AstNodeModule* nodep) override {
        nodep->v3warn(E_UNSUPPORTED,
                      "Unsupported: " << nodep->verilogKwd() << " in a precompiled library");
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    explicit ConvertPrecompiledHeaderVisitor(AstNetlist* rootp)
        : m_convertedRootListp{new AstTextBlock{rootp->fileline()}}
        , m_scopes{rootp} {
        collect(rootp);
        iterateConst(rootp);
    }
    ~ConvertPrecompiledHeaderVisitor() override {
        m_convertedRootListp->deleteTree();
        for (AstNode* const nodep : m_ownedp) nodep->deleteTree();
    };

    AstTextBlock* getTree() { return m_convertedRootListp; }
};

static void stripArgDefaults(AstNetlist* rootp) {
    std::vector<AstVar*> varps;
    rootp->foreach([&](AstVar* varp) {
        if (varp->isFuncLocal() && varp->direction() == VDirection::INPUT && varp->valuep())
            varps.push_back(varp);
    });
    for (AstVar* const varp : varps) {
        AstNode* const valuep = varp->valuep();
        VL_DO_DANGLING(valuep->unlinkFrBack()->deleteTree(), valuep);
    }
}

static string lintOffs() {
    const FileLine* const flp = v3Global.rootp()->fileline();
    string out = "// verilator lint_save\n";
    for (int i = V3ErrorCode::EC_FIRST_WARN + 1; i < V3ErrorCode::_ENUM_MAX; ++i) {
        const V3ErrorCode code{i};
        if (!flp->warnIsOff(code)) continue;
        out += "// verilator lint_off "s + code.ascii() + "\n";
    }
    return out;
}

static string libFlags() {
    string out = "/*verilator precompiled_lib_flags ";
    const char* sepp = "";
    const auto add = [&](bool cond, const char* namep) {
        if (cond) {
            out += sepp;
            out += namep;
            sepp = ",";
        }
    };
    add(v3Global.usesTiming(), "timing");
    add(v3Global.hasClasses(), "classes");
    add(v3Global.useCovergroup(), "covergroups");
    add(v3Global.hasEvents(), "events");
    add(v3Global.assignsEvents(), "assign_events");
    add(v3Global.usesZeroDelay(), "zero_delay");
    add(v3Global.rootp()->delaySchedulerp(), "delay_scheduler");
    add(v3Global.rootp()->dynamicTriggerSchedulerp(), "dynamic_trigger_scheduler");
    add(v3Global.opt.profExec(), "prof_exec");
    return out + "*/\n\n";
}

//######################################################################
// Merge each library container into its twin from the sources

static int libIndexOf(const FileLine* flp) {
    const std::vector<V3LinkInfo>& links = v3Global.opt.links();
    for (size_t i = 0; i < links.size(); ++i) {
        if (links[i].filenameno() == flp->filenameno()) return static_cast<int>(i);
    }
    return -1;
}

using MemberKey = std::pair<std::string, VNType>;  // A container member's name and node type
struct MemberKeyHash final {
    size_t operator()(const MemberKey& key) const {
        return (V3Hash{key.first} + static_cast<uint32_t>(key.second)).value();
    }
};

class LibMerge final {
public:
    std::unordered_map<AstNode*, AstNode*> m_replaced;  // loser -> survivor
    std::vector<AstNode*> m_losersp;  // Freed only after repointLinks()

    // 'loserp' may or may not still be linked: replaceWith() already unlinked it, a plain
    // drop did not. Record both the same way and let deleteLosers() sort it out.
    void replace(AstNode* loserp, AstNode* survivorp) {
        m_replaced.emplace(loserp, survivorp);
        m_losersp.push_back(loserp);
    }
    bool empty() const { return m_losersp.empty(); }
};

// Out-of-class definitions of methods whose class was replaced: the library's copy of the
// class brings its own, so these are dropped rather than retargeted
static void deleteOutOfClassFuncs(AstNodeModule* destp,
                                  const std::unordered_set<std::string>& replacedClasses) {
    if (replacedClasses.empty()) return;
    std::vector<AstNode*> deadp;
    for (AstNode* p = destp->stmtsp(); p; p = p->nextp()) {
        const AstNodeFTask* const ftaskp = VN_CAST(p, NodeFTask);
        if (!ftaskp) continue;
        const AstNode* const qualp = ftaskp->classOrPackagep();
        if (!qualp) continue;  // A plain container-level subroutine
        if (replacedClasses.find(qualp->name()) != replacedClasses.end()) deadp.push_back(p);
    }
    for (AstNode* p : deadp) {
        p->unlinkFrBack();
        VL_DO_DANGLING(p->deleteTree(), p);
    }
}

// True if 'nodep' is a class declaring parameter ports
static bool isClassTemplate(const AstNode* nodep) {
    const AstClass* const classp = VN_CAST(nodep, Class);
    if (!classp) return false;
    for (const AstNode* p = classp->membersp(); p; p = p->nextp()) {
        if (const AstVar* const varp = VN_CAST(p, Var)) {
            if (varp->isGParam()) return true;
        } else if (const AstParamTypeDType* const ptypep = VN_CAST(p, ParamTypeDType)) {
            if (ptypep->isGParam()) return true;
        }
    }
    return false;
}

// The library's default specialization shares its source template's name, but is not its twin:
// V3Param uses it in place of a clone, so the template stays. Marks it, so LinkDot does not let
// it hide the template.
static bool isDefaultOfTemplate(AstNode* libp, const AstNode* srcp) {
    if (!isClassTemplate(srcp) || isClassTemplate(libp)) return false;
    VN_AS(libp, Class)->precompiledDefault(true);
    return true;
}

static void mergeInto(AstNodeModule* libp, AstNodeModule* destp, LibMerge& merge) {
    std::unordered_map<MemberKey, AstNode*, MemberKeyHash> destMembers;
    for (AstNode* p = destp->stmtsp(); p; p = p->nextp()) {
        if (VN_IS(p, TypedefFwd) || p->name().empty()) continue;
        destMembers.emplace(MemberKey{p->name(), p->type()}, p);
    }

    std::unordered_set<std::string> replacedClasses;
    AstNode* appendp = nullptr;
    for (AstNode *nextp, *p = libp->stmtsp(); p; p = nextp) {
        nextp = p->nextp();
        AstNode* loserp = nullptr;
        if (!p->name().empty() && !VN_IS(p, TypedefFwd)) {
            const auto it = destMembers.find(MemberKey{p->name(), p->type()});
            if (it != destMembers.end()) {
                loserp = it->second;
                destMembers.erase(it);
            }
        }
        p->unlinkFrBack();
        if (loserp && isDefaultOfTemplate(p, loserp)) loserp = nullptr;
        if (loserp) {
            replacedClasses.insert(p->name());
            loserp->replaceWith(p);  // Library member takes its place
            merge.replace(loserp, p);  // Freed once no link points at it
        } else {
            // Library-only members (specializations), kept in their original order
            appendp = AstNode::addNext(appendp, p);
        }
    }
    deleteOutOfClassFuncs(destp, replacedClasses);

    if (appendp) destp->addStmtsp(appendp);
}

// $unit is not duplicated as a container, so its members are reconciled in place: where the
// library declares the same name, the source copy is dropped outright and references to it
// move to the library's
static void combineDollarUnitPkg(AstNetlist* netlistp, LibMerge& merge) {
    AstPackage* const unitp = netlistp->dollarUnitPkgp();
    if (!unitp) return;

    std::unordered_map<MemberKey, AstNode*, MemberKeyHash> srcMembers;
    // Index what came from the user's own source
    for (AstNode* stmtp = unitp->stmtsp(); stmtp; stmtp = stmtp->nextp()) {
        if (stmtp->name().empty()) continue;
        if (VN_IS(stmtp, TypedefFwd)) continue;  // Forward declarations may legally repeat
        if (libIndexOf(stmtp->fileline()) != -1) continue;
        srcMembers.emplace(MemberKey{stmtp->name(), stmtp->type()}, stmtp);
    }
    if (srcMembers.empty()) return;

    std::unordered_set<std::string> replacedClasses;
    for (AstNode* stmtp = unitp->stmtsp(); stmtp; stmtp = stmtp->nextp()) {
        if (stmtp->name().empty() || VN_IS(stmtp, TypedefFwd)) continue;
        if (libIndexOf(stmtp->fileline()) == -1) continue;
        const auto it = srcMembers.find(MemberKey{stmtp->name(), stmtp->type()});
        if (it == srcMembers.end() || isDefaultOfTemplate(stmtp, it->second)) continue;
        replacedClasses.insert(it->second->name());
        merge.replace(it->second, stmtp);  // Source copy loses to the library's
        srcMembers.erase(it);
    }

    deleteOutOfClassFuncs(unitp, replacedClasses);
}

static void repointLinks(AstNetlist* rootp, const LibMerge& merge) {
    if (merge.empty()) return;
    rootp->foreach([&merge](AstNode* nodep) {  // Starts at rootp, so netlist links are covered
        nodep->foreachLink([&merge](AstNode** linkpp, const char*) {
            if (!*linkpp) return;
            const auto it = merge.m_replaced.find(*linkpp);
            if (it != merge.m_replaced.end()) *linkpp = it->second;
        });
    });
}

static void deleteLosers(LibMerge& merge) {
    for (AstNode* loserp : merge.m_losersp) {
        if (loserp->backp()) loserp->unlinkFrBack();  // replaceWith() already unlinked some
        VL_DO_DANGLING(loserp->deleteTree(), loserp);
    }
    merge.m_losersp.clear();
    merge.m_replaced.clear();
}

static void combinePrecompiledLib(AstNetlist* rootp) {
    LibMerge merge;
    std::unordered_map<std::string, std::vector<AstNodeModule*>> groups;
    for (AstNodeModule* modp = rootp->modulesp(); modp; modp = VN_AS(modp->nextp(), NodeModule)) {
        if (!modp->isConstPool()) groups[modp->name()].push_back(modp);
    }

    for (auto& pair : groups) {
        std::vector<AstNodeModule*>& group = pair.second;
        if (group.size() < 2) continue;
        UASSERT_OBJ(group.size() == 2, group[0], "More than two declarations of a container");
        const bool aIsLib = libIndexOf(group[0]->fileline()) != -1;
        const bool bIsLib = libIndexOf(group[1]->fileline()) != -1;
        UASSERT_OBJ((aIsLib && !bIsLib) || (bIsLib && !aIsLib), group[0],
                    "Duplicate containers are not a precompiled/source pair");

        AstNodeModule* const libp = aIsLib ? group[0] : group[1];
        AstNodeModule* const srcp = bIsLib ? group[0] : group[1];
        mergeInto(libp, srcp, merge);  // Library members win; srcp survives
        srcp->level(std::max(libp->level(), srcp->level()));
        merge.replace(libp, srcp);  // The emptied library container itself
    }

    combineDollarUnitPkg(rootp, merge);

    // Every link first, then the frees -- the walk must never stand on a freed node
    repointLinks(rootp, merge);
    deleteLosers(merge);
}

//######################################################################
// Mark precompiled, as a visitor of each AstNode

class MarkPrecompiledVisitor final : public VNVisitor {

    bool m_insideClass = false;  // Whether the node is inside of a class

    // VISITORS

    void visit(AstNodeModule* nodep) override {
        VL_RESTORER(m_insideClass);
        m_insideClass = VN_IS(nodep, Class);
        nodep->precompiledLibIdx(libIndexOf(nodep->fileline()));
        iterateChildren(nodep);
    }

    void visit(AstVar* nodep) override {
        nodep->precompiledLibIdx(libIndexOf(nodep->fileline()));
        if (nodep->isPrecompiled() && V3PrecompiledLib::libScopeStorage(nodep, m_insideClass)) {
            // The archive owns this storage. Public as in the library's own build, which also
            // gives it the same C++ name. Calls into the archive may write it, so logic reading
            // it is re-evaluated after them, as after a DPI export. The archive established its
            // initial value when it was built, and its root _eval_static runs before ours, so
            // initializing it here would overwrite state the library has set up.
            UINFO(4, "Var: " << nodep << " is storage in library " << nodep->precompiledLibIdx());
            nodep->sigPublic(true);
            nodep->setWrittenByDpi();
            nodep->noCReset(true);
            if (AstNode* const valuep = nodep->valuep()) {
                VL_DO_DANGLING(pushDeletep(valuep->unlinkFrBack()), valuep);
            }
        }
        iterateChildren(nodep);
    }

    void visit(AstNodeFTask* nodep) override {
        const int libIdx = libIndexOf(nodep->fileline());
        nodep->precompiledLibIdx(libIdx);
        // The library built its published subroutines with a process, and its tasks as
        // coroutines when it used timing; see V3Task
        if (nodep->isPrecompiled() && V3PrecompiledLib::publishedAbi(nodep)) {
            nodep->setNeedsVlProcess();
            if (nodep->verilogTask() && v3Global.opt.links()[libIdx].usesTiming()) {
                nodep->isSuspendable(true);
            }
        }
        iterateChildren(nodep);
    }

    void visit(AstConstraint* nodep) override {
        nodep->precompiledLibIdx(libIndexOf(nodep->fileline()));
        iterateChildren(nodep);
    }

    void visit(AstNodeUOrStructDType* nodep) override {
        nodep->precompiledLibIdx(libIndexOf(nodep->fileline()));
        iterateChildren(nodep);
    }

    void visit(AstNode* nodep) override {
        // Default: Just iterate
        iterateChildren(nodep);
    }

public:
    // CONSTRUCTORS
    explicit MarkPrecompiledVisitor(AstNetlist* rootp) { iterate(rootp); }
};

//######################################################################
// V3PrecompiledLib class functions

void V3PrecompiledLib::createHeader(AstNetlist* rootp) {
    UINFO(2, __FUNCTION__ << ":");
    AstVFile* const vfilep = new AstVFile{rootp->fileline(), v3Global.opt.makeDir() + "/"
                                                                 + v3Global.opt.prefix() + ".sv"};
    AstTextBlock* const blockp = new AstTextBlock{rootp->fileline()};
    vfilep->tblockp(blockp);
    // Unformatted, then a line at a time, as the formatter indents per write
    std::stringstream text;
    {
        ConvertPrecompiledHeaderVisitor visitor{rootp};
        V3EmitV::verilogForTree(visitor.getTree(), text);
    }
    // Add one line at a time, otherwise formatting breaks
    for (string line; std::getline(text, line);) blockp->add(line + "\n");
    rootp->addFilesp(vfilep);
    rootp->precompiledHeaderp(vfilep);
    stripArgDefaults(rootp);
}

void V3PrecompiledLib::finishHeader(AstNetlist* rootp) {
    UINFO(2, __FUNCTION__ << ":");
    AstVFile* const vfilep = rootp->precompiledHeaderp();
    UASSERT_OBJ(vfilep, rootp, "No header for the precompiled library");
    const string guard = "VERILATOR_LIB_" + VString::upcase(v3Global.opt.prefix()) + "_SV_";
    const string prologue = "`ifndef " + guard + "\n`define " + guard + "\n\n"
                            + "/*verilator precompiled_lib_prefix " + v3Global.opt.prefix()
                            + "*/\n" + "/*verilator precompiled_lib_version "
                            + v3Global.opt.version() + "*/\n" + libFlags() + lintOffs() + "\n";
    AstTextBlock* const blockp = vfilep->tblockp();
    blockp->nodesp()->addHereThisAsNext(new AstText{rootp->fileline(), prologue});
    blockp->add("\n// verilator lint_restore\n\n`endif  // " + guard + "\n");
}

void V3PrecompiledLib::linkLibs(AstNetlist* rootp) {
    UINFO(2, __FUNCTION__ << ":");
    combinePrecompiledLib(rootp);
    { MarkPrecompiledVisitor{rootp}; }  // Destruct before checking
    V3Global::dumpCheckGlobalTree("precomplink", 0, dumpTreeEitherLevel() >= 6);
}

bool V3PrecompiledLib::fromPrecompiledLib(const AstNode* nodep) {
    if (!v3Global.opt.linksWithPrecompiled()) return false;
    return libIndexOf(nodep->fileline()) != -1;
}

// Declared by the user, so a prototype for it appears in the generated .sv.
bool V3PrecompiledLib::publishedAbi(const AstNodeFTask* nodep) {
    // Signatures fixed by a contract that is not ours
    if (nodep->taskPublic() || nodep->dpiExport() || nodep->dpiImport()) return false;
    return nodep->verilogFunction() || nodep->verilogTask() || nodep->isConstructor();
}

// Synthesized by Verilator as a class member, so it appears in no header and the consumer
// regenerates its own from its own class.
bool V3PrecompiledLib::generatedAbi(const AstNodeFTask* nodep, const AstClass* classp) {
    if (!classp || !nodep->classMethod()) return false;  // Only class methods share a vtable
    if (nodep->isConstructor()) return false;  // Published; and cannot be virtual
    return !nodep->verilogFunction() && !nodep->verilogTask();
}

// Whether a library variable becomes storage in a syms scope (a package, module, or class
// package) rather than a per-object class member, so code on the other side of the library
// boundary accesses it directly. Before V3Class hoists class statics into their class package,
// lifetime is what distinguishes them.
bool V3PrecompiledLib::libScopeStorage(const AstVar* varp, bool insideClass) {
    // Prototype arguments in the library header are declared there too, and a parameter's
    // value is needed for elaboration
    if (varp->isParam() || varp->isIO() || varp->isFuncLocal()) return false;
    if (insideClass) return varp->lifetime().isStatic();
    return true;
}
