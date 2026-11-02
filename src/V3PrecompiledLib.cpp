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
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3PrecompiledLib.h"

#include "V3Dead.h"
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
        if (VString::startsWith(nodep->name(), "__V")) return;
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
        if (nodep->name() == "randomize" || nodep->name() == "srandom") return;

        // Internal functions, e.g. an implicit pre_randomize, are not verilogFunction()
        const bool isFunc
            = nodep->verilogFunction() || nodep->isConstructor() || VN_IS(nodep, Func);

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
    for (int i = V3ErrorCode::EC_MIN; i < V3ErrorCode::_ENUM_MAX; ++i) {
        const V3ErrorCode code{i};
        if (!code.lintError()) continue;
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
    return out + "*/\n\n";
}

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

// Declared by the user, so a prototype for it appears in the generated .svh.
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
