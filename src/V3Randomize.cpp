// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Generate randomization procedures
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2003-2027 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************
// V3Randomize's Transformations:
//
// Each randomize() method call:
//      Mark class of object on which randomize() is called
// Mark all classes that inherit from previously marked classed
// Mark all classes whose instances are randomized member variables of marked classes
// Each marked class:
//      * define a virtual randomize() method that randomizes its random variables
// Each call to randomize():
//      * define __Vrandwith### functions for randomize() calls with inline constraints and
//        put then into randomized classes
//      * replace calls to randomize() that use inline constraints with calls to __Vrandwith###
//        functions
// The constraints of each randomize() are lowered by the constraint solver
// back-end (V3SolverBackend.h); this file is the solver-neutral front end.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "verilatedos.h"

#include "V3Randomize.h"

#include "V3Ast.h"
#include "V3ConstPool.h"
#include "V3Error.h"
#include "V3FileLine.h"
#include "V3Global.h"
#include "V3LinkLValue.h"
#include "V3MemberMap.h"
#include "V3SolverBackend.h"
#include "V3UniqueNames.h"

#include <queue>
#include <set>
#include <tuple>
#include <utility>

VL_DEFINE_DEBUG_FUNCTIONS;

// ######################################################################
// General file-level definitions

static constexpr const char* BASIC_RANDOMIZE_FUNC_NAME = "__VBasicRand";

using ActiveSet = std::unordered_set<const AstClass*>;

// ######################################################################
// Determines if a class is used with randomization

enum ClassRandom : uint8_t {
    NONE,  // randomize() is not called
    IS_RANDOMIZED,  // randomize() is called
    IS_RANDOMIZED_GLOBAL,  // randomize() is called with global constraints
    IS_RANDOMIZED_INLINE,  // randomize() with args is called
    IS_STD_RANDOMIZED,  // std::randomize() is called
};

// ######################################################################
// Establishes the target of a rand_mode() call

struct RandModeTarget final {
    // MEMBERS
    AstVar* const receiverp;  // Variable that is the target of the rand_mode() call
    AstNodeExpr* const fromp;  // Expression from which the rand_mode() call originates
    AstClass* const classp;  // Class in which rand_mode should be set

    // METHODS
    static RandModeTarget get(AstNodeExpr* fromp, AstNodeModule* modp) {
        if (!fromp) return {nullptr, nullptr, VN_AS(modp, Class)};
        if (AstDynArraySel* const selp = VN_CAST(fromp, DynArraySel)) {
            return RandModeTarget::get(selp->fromp(), modp);
        }
        if (AstQueueSel* const selp = VN_CAST(fromp, QueueSel)) {
            return RandModeTarget::get(selp->fromp(), modp);
        }
        AstVar* receiverp = nullptr;
        AstClass* classp = VN_CAST(modp, Class);
        if (AstVarRef* const varrefp = VN_CAST(fromp, VarRef)) {
            receiverp = varrefp->varp();
            if (receiverp->isRand()) {
                fromp = nullptr;
                if (receiverp->lifetime().isStatic()) {
                    classp = VN_AS(varrefp->classOrPackagep(), Class);
                }
            }
        } else if (AstMemberRef* const memberRefp = VN_CAST(fromp, MemberRef)) {
            receiverp = memberRefp->varp();
            if (receiverp->isRand()) {
                fromp = memberRefp->fromp();
                classp = VN_AS(fromp->dtypep()->skipRefp(), ClassRefDType)->classp();
            }
        }
        UASSERT_OBJ(receiverp, fromp, "Unknown rand_mode() receiver");
        if (!receiverp->isRand()) {
            AstClassRefDType* const classRefDtp
                = VN_CAST(receiverp->dtypep()->skipRefp(), ClassRefDType);
            if (classRefDtp) classp = classRefDtp->classp();
        }
        return {receiverp, fromp, classp};
    }
};

// Check a rand/randc variable's type against IEEE 1800-2023 18.4's
// allowed list. Purely diagnostic: codegen sites that would otherwise
// mishandle one of these types guard themselves on V3Error::errorCount()
// rather than relying on anything checked here.
static void checkRandTypeEligibility(AstNode* contextp, AstNodeDType* dtypep, bool isRandc) {
    dtypep = dtypep->skipRefp();
    if (AstNodeDType* const subp = dtypep->subDTypep()) {
        checkRandTypeEligibility(contextp, subp, isRandc);  // Containers inherit rand/randc kind
        return;
    }
    if (VN_IS(dtypep, ClassRefDType)) {
        // rand on a class handle is legal (recursive randomization).
        // Only randc is disallowed.
        if (isRandc) {
            contextp->v3error("'randc' on an object handle (IEEE 1800-2023 18.4: object "
                              "handles shall not be declared randc)");
        }
        return;
    }
    if (const AstIfaceRefDType* const ifacep = VN_CAST(dtypep, IfaceRefDType)) {
        // A class property can only hold a *virtual* interface handle --
        // a plain interface can't be a class member at all -- so a
        // rand-qualified var landing here is always the virtual kind.
        UASSERT_OBJ(ifacep->isVirtual(), dtypep, "Non-virtual interface as class property type");
        // Not in 18.4's enumerated random-variable domain, same reasoning
        // as chandle/string/event; also generates C++ that does not
        // compile if left unchecked.
        contextp->v3error("'rand'/'randc' on a virtual interface handle (not "
                          "in IEEE 1800-2023 18.4's random-variable type domain)");
        return;
    }
    if (const AstNodeUOrStructDType* const structp = VN_CAST(dtypep, NodeUOrStructDType)) {
        if (structp->packed()) return;  // Integral by construction; members checked separately
        if (VN_IS(structp, UnionDType)) {
            contextp->v3error("'rand'/'randc' on an unpacked union (IEEE "
                              "1800-2023 18.4: unpacked unions shall not be declared as rand "
                              "or randc)");
            return;
        }
        for (AstMemberDType* const memberp : structp->memberspList()) {
            // Each unpacked-struct member independently declares its own rand/randc.
            if (memberp->rand().isRandomizable()) {
                checkRandTypeEligibility(memberp, memberp->subDTypep(), memberp->rand().isRandC());
            }
        }
        return;
    }
    const AstBasicDType* const basicp = VN_CAST(dtypep, BasicDType);
    // V3Width has already resolved every dtype by this pass, and every
    // other leaf kind (class handle, virtual interface, struct/union) was
    // already dispatched above, so a rand-qualified var's dtype can only
    // be a BasicDType here.
    UASSERT_OBJ(basicp, dtypep, "Unexpected non-basic leaf dtype for rand var");
    if (basicp->isDouble()) {
        // rand on a real variable is legal; only randc is disallowed.
        if (isRandc) {
            contextp->v3error("'randc' on a real variable (IEEE 1800-2023 18.4: "
                              "real variables shall not be declared randc)");
        }
        return;
    }
    switch (basicp->keyword()) {
    case VBasicDTypeKwd::STRING:
    case VBasicDTypeKwd::CHANDLE:
    case VBasicDTypeKwd::EVENT: {
        const char* const articlep = basicp->keyword() == VBasicDTypeKwd::EVENT ? "an" : "a";
        contextp->v3error("'rand'/'randc' on " << articlep << " " << basicp->keyword().typeName()
                                               << " variable (not in IEEE 1800-2023 18.4's "
                                                  "random-variable type domain)");
        break;
    }
    default: break;
    }
}

// True if any operand is marked as random-dependent
static bool anyOpRandDependent(const AstNode* nodep) {
    return (nodep->op1p() && nodep->op1p()->user1()) || (nodep->op2p() && nodep->op2p()->user1())
           || (nodep->op3p() && nodep->op3p()->user1())
           || (nodep->op4p() && nodep->op4p()->user1());
}

// For a static member of a class that is neither a base nor a derived class of classp,
// return that class, else nullptr
static const AstClass* foreignStaticClassp(const AstClass* classp, const AstVar* varp) {
    if (!varp->lifetime().isStatic()) return nullptr;
    const AstClass* const declClassp = VN_CAST(varp->aboveLoopp(), Class);
    return declClassp && !AstClass::isClassRelated(classp, declClassp) ? declClassp : nullptr;
}

// Class of a class handle, or of an array/assoc/queue of class handles, else nullptr
static const AstClass* handleClassp(const AstVar* varp) {
    const AstNodeDType* dtypep = varp->dtypep()->skipRefp();
    while (const AstNodeDType* const subp = dtypep->subDTypep()) dtypep = subp->skipRefp();
    const AstClassRefDType* const classRefp = VN_CAST(dtypep, ClassRefDType);
    return classRefp ? classRefp->classp() : nullptr;
}

// True if classp reaches declClassp's members through rand class handles
static bool reachesThroughRandHandle(const AstClass* classp, const AstClass* declClassp,
                                     ActiveSet& visited) {
    return classp->existsMember([&](const AstClass*, const AstVar* varp) {
        if (!varp->rand().isRandomizable()) return false;
        const AstClass* const memberClassp = handleClassp(varp);
        if (!memberClassp) return false;
        if (AstClass::isClassExtendedFrom(memberClassp, declClassp)) return true;
        return visited.insert(memberClassp).second
               && reachesThroughRandHandle(memberClassp, declClassp, visited);
    });
}

//######################################################################
// Visitor that marks classes needing a randomize() method

class RandomizeMarkVisitor final : public VNVisitor {
    // NODE STATE
    // Cleared on Netlist
    //  AstClass::user1()       -> bool.  Set true to indicate needs randomize processing
    //  AstNodeModule::user1()  -> bool.  Set true to indicate needs std::randomize processing
    //  AstNodeExpr::user1()    -> bool.  Set true to indicate constraint expression depending on a
    //                                    randomized variable
    //  AstVar::user1()         -> bool.  Set true to indicate needs rand_mode
    //  AstVar::user2p()        -> AstNodeModule*. Pointer to containing module
    //  AstNodeFTask::user2p()  -> AstNodeModule*. Pointer to containing module
    //  AstMemberRef::user2p()  -> AstNodeModule*. Pointer to containing module
    const VNUser1InUse m_inuser1;
    const VNUser2InUse m_inuser2;

    using DerivedSet = std::unordered_set<AstClass*>;
    using BaseToDerivedMap = std::unordered_map<const AstClass*, DerivedSet>;

    BaseToDerivedMap m_baseToDerivedMap;  // Mapping from base classes to classes that extend them
    BaseToDerivedMap m_allDerivedMap;  // As m_baseToDerivedMap, but complete before traversal
    AstClass* m_classp = nullptr;  // Current class
    AstNode* m_constraintExprGenp = nullptr;  // Current constraint or constraint if expression
    AstNodeModule* m_modp;  // Current module
    AstNodeStmt* m_stmtp = nullptr;  // Current statement
    AstNodeFTaskRef* m_stdRandCallp = nullptr;  // Current std::randomize() call
    bool m_inStdWith = false;  // True when inside a 'with {}' clause
    std::set<AstNodeVarRef*> m_staticRefs;  // References to static variables under `with` clauses
    AstWith* m_withp = nullptr;  // Current 'with' constraint node
    const AstClass* m_constraintClassp = nullptr;  // Class of the current class constraint

    // METHODS
    // Mark all rand variables in IS_RANDOMIZED_GLOBAL classes as globalConstrained
    void markGlobalConstrainedVars(AstClass* classp) {
        for (const AstClass* cp = classp; cp;
             cp = cp->extendsp() ? cp->extendsp()->classp() : nullptr) {
            for (AstNode* const memberp : cp->memberspList()) {
                AstVar* const varp = VN_CAST(memberp, Var);
                if (!varp) continue;
                if (varp->rand().isRandomizable()) varp->globalConstrained(true);
            }
        }
    }
    // Check if a variable is listed in std::randomize() arguments
    bool isVarInStdRandomizeArgs(const AstVar* varp) const {
        if (!m_inStdWith || !m_stdRandCallp) return false;

        for (AstArg* const argp : m_stdRandCallp->argspList()) {
            const AstNodeExpr* exprp = argp->exprp();
            // Traverse through expression to find the base variable
            while (exprp) {
                if (const AstNodeVarRef* const varrefp = VN_CAST(exprp, NodeVarRef)) {
                    if (varrefp->varp() == varp) return true;
                    break;
                }
                if (const AstMemberRef* const memberRefp = VN_CAST(exprp, MemberRef)) {
                    if (memberRefp->varp() == varp) return true;
                    exprp = memberRefp->fromp();
                } else if (const AstArraySel* const arrselp = VN_CAST(exprp, ArraySel)) {
                    exprp = arrselp->fromp();
                } else if (const AstDynArraySel* const selp = VN_CAST(exprp, DynArraySel)) {
                    exprp = selp->fromp();
                } else if (const AstStructSel* const strselp = VN_CAST(exprp, StructSel)) {
                    exprp = strselp->fromp();
                } else if (const AstCMethodHard* const methodp = VN_CAST(exprp, CMethodHard)) {
                    exprp = methodp->fromp();
                } else {
                    break;
                }
            }
        }
        return false;
    }
    // True if classp, or a class derived from it, reaches declClassp through rand handles
    bool hierarchyReaches(const AstClass* classp, const AstClass* declClassp,
                          ActiveSet& visited) const {
        if (reachesThroughRandHandle(classp, declClassp, visited)) return true;
        const auto it = m_allDerivedMap.find(classp);
        if (it == m_allDerivedMap.end()) return false;
        for (const AstClass* const derivedp : it->second) {
            if (hierarchyReaches(derivedp, declClassp, visited)) return true;
        }
        return false;
    }
    // True for a static rand member of another class that neither the class of the current
    // constraint nor one derived from it reaches through rand class handles: a state
    // variable of the constraint (IEEE 1800-2023 18.4)
    bool isStateStatic(const AstVar* varp) const {
        if (!m_constraintClassp) return false;
        const AstClass* const declClassp = foreignStaticClassp(m_constraintClassp, varp);
        if (!declClassp) return false;
        ActiveSet visited;
        return !hierarchyReaches(m_constraintClassp, declClassp, visited);
    }
    void markMembers(const AstClass* nodep) {
        for (const AstClass* classp = nodep; classp;
             classp = classp->extendsp() ? classp->extendsp()->classp() : nullptr) {
            for (AstNode* const memberp : classp->memberspList()) {
                AstVar* const varp = VN_CAST(memberp, Var);
                if (!varp) continue;
                // If member is randomizable and of class type, mark its class
                if (varp->rand().isRandomizable()) {
                    const AstNodeDType* const varDtypep = varp->dtypep()->skipRefp();
                    const AstClassRefDType* classRefp = VN_CAST(varDtypep, ClassRefDType);
                    if (!classRefp) {
                        const AstNodeDType* subDTypep = varDtypep->subDTypep();
                        if (subDTypep) subDTypep = subDTypep->skipRefp();
                        classRefp = VN_CAST(subDTypep, ClassRefDType);
                    }
                    if (classRefp) {
                        AstClass* const rclassp = classRefp->classp();
                        if (!rclassp->user1()) {
                            rclassp->user1(IS_RANDOMIZED_GLOBAL);
                            markGlobalConstrainedVars(rclassp);
                            markMembers(rclassp);
                            markDerived(rclassp);
                        }
                    }
                    // If the class is randomized inline, all members use rand mode
                    if (nodep->user1() == IS_RANDOMIZED_INLINE) {
                        RandomizeMode randMode = {};
                        randMode.usesMode = true;
                        varp->user1(randMode.asUQuad);
                    }
                }
            }
        }
    }
    void markDerived(const AstClass* nodep) {
        const auto it = m_baseToDerivedMap.find(nodep);
        if (it != m_baseToDerivedMap.end()) {
            for (auto* classp : it->second) {
                if (classp->user1() < nodep->user1()) {
                    classp->user1(nodep->user1());
                    markMembers(classp);
                    markDerived(classp);
                }
            }
        }
    }
    void markAllDerived() {
        for (const auto& p : m_baseToDerivedMap) {
            if (p.first->user1()) markDerived(p.first);
        }
    }
    void setPackageRefs() {
        for (AstNodeVarRef* staticRefp : m_staticRefs) {
            UINFO(9, "Updated classOrPackage ref for " << staticRefp->name());
            staticRefp->classOrPackagep(VN_AS(staticRefp->varp()->user2p(), NodeModule));
        }
    }
    void markNestedGlobalConstrainedRecurse(AstNode* nodep) {
        if (const AstVarRef* const refp = VN_CAST(nodep, VarRef)) {
            AstVar* const varp = refp->varp();
            if (varp->globalConstrained()) return;
            varp->globalConstrained(true);
        } else if (const AstMemberRef* const memberRefp = VN_CAST(nodep, MemberRef)) {
            if (memberRefp->varp()) {
                AstVar* const varp = memberRefp->varp();
                if (varp->globalConstrained()) return;
                varp->globalConstrained(true);
            }
            markNestedGlobalConstrainedRecurse(memberRefp->fromp());
        }
    }

    // Build MemberRef chain from variable path
    AstNodeExpr* buildMemberRefChain(AstVarRef* rootVarRefp, const std::vector<AstVar*>& path) {
        AstNodeExpr* exprp = rootVarRefp->cloneTree(false);
        for (AstVar* memberVarp : path) {
            AstMemberRef* memberRefp
                = new AstMemberRef{rootVarRefp->fileline(), exprp, memberVarp};
            memberRefp->user2p(m_classp);
            exprp = memberRefp;
        }
        return exprp;
    }

    // Process a single constraint during nested constraint cloning
    void processNestedConstraint(AstConstraint* const constrp, AstVarRef* rootVarRefp,
                                 const std::vector<AstVar*>& newPath, AstClass* targetClassp) {
        std::string pathPrefix = rootVarRefp->name();
        for (AstVar* pathMemberVarp : newPath) {
            pathPrefix += GLOBAL_CONSTRAINT_SEPARATOR + pathMemberVarp->name();
        }

        const std::string newName = pathPrefix + GLOBAL_CONSTRAINT_SEPARATOR + constrp->name();

        // Check if this constraint already exists in the target class
        bool isDuplicate = false;
        targetClassp->foreachMember([&](AstClass* const, AstConstraint* const existingConstrp) {
            if (existingConstrp->name() == newName) {
                // Multiple paths lead to same constraint - unsupported pattern
                isDuplicate = true;
            }
        });
        if (isDuplicate) return;

        AstConstraint* const cloneConstrp = constrp->cloneTree(false);
        cloneConstrp->name(newName);

        // FuncRefs are converted after the traversal. Converting moves the args under the new
        // MethodCall, where foreach would not visit VarRefs or nested calls such as add(lim()).
        std::vector<AstFuncRef*> funcRefps;
        cloneConstrp->foreach([&](AstNodeExpr* exprp) {
            if (AstVarRef* const varRefp = VN_CAST(exprp, VarRef)) {
                if (!varRefp->varp()->isClassMember() || varRefp->varp()->lifetime().isStatic())
                    return;
                AstNodeExpr* const chainp = buildMemberRefChain(rootVarRefp, newPath);
                AstMemberRef* const finalRefp
                    = new AstMemberRef{varRefp->fileline(), chainp, varRefp->varp()};
                finalRefp->user2p(m_classp);
                varRefp->replaceWith(finalRefp);
                VL_DO_DANGLING(pushDeletep(varRefp), varRefp);
            } else if (AstFuncRef* const funcRefp = VN_CAST(exprp, FuncRef)) {
                // Static and non-member calls are correctly qualified already
                if (funcRefp->taskp()->classMethod() && !funcRefp->taskp()->isStatic()) {
                    funcRefps.push_back(funcRefp);
                }
            }
        });
        for (AstFuncRef* funcRefp : funcRefps) {
            AstNodeExpr* const chainp = buildMemberRefChain(rootVarRefp, newPath);
            AstArg* const argsp
                = funcRefp->argsp() ? funcRefp->argsp()->unlinkFrBackWithNext() : nullptr;
            AstMethodCall* const callp
                = new AstMethodCall{funcRefp->fileline(), chainp, funcRefp->name(), argsp};
            callp->taskp(funcRefp->taskp());
            callp->classOrPackagep(funcRefp->classOrPackagep());
            callp->dtypep(funcRefp->dtypep());
            callp->superReference(funcRefp->superReference());
            funcRefp->replaceWith(callp);
            VL_DO_DANGLING(pushDeletep(funcRefp), funcRefp);
        }
        funcRefps.clear();

        // Add constraint directly to the target class
        targetClassp->addMembersp(cloneConstrp);
        // Immediately iterate to set user1 marks, as a constraint of the target class
        VL_RESTORER(m_classp);
        m_classp = targetClassp;
        iterateConst(cloneConstrp);
    }

    // Clone constraints from nested rand class members.
    void cloneNestedConstraintsRecurse(AstVarRef* rootVarRefp, AstClass* classp,
                                       const std::vector<AstVar*>& pathToClass,
                                       AstClass* targetClassp, ActiveSet& activeClasses) {
        // Keep the most-derived constraint of each name, in declaration order for soft priority.
        std::vector<AstConstraint*> constraints;
        std::unordered_map<std::string, AstConstraint*> effective;
        classp->foreachMember([&](AstClass*, AstConstraint* const constrp) {
            constraints.push_back(constrp);
            effective[constrp->name()] = constrp;
        });
        for (AstConstraint* const constrp : constraints) {
            if (effective.at(constrp->name()) == constrp) {
                processNestedConstraint(constrp, rootVarRefp, pathToClass, targetClassp);
            }
        }

        for (AstNode* const memberNodep : classp->memberspList()) {
            AstVar* const memberVarp = VN_CAST(memberNodep, Var);
            if (!memberVarp) continue;
            if (!memberVarp->rand().isRandomizable()) continue;
            const AstClassRefDType* const memberClassRefp
                = VN_CAST(memberVarp->dtypep()->skipRefp(), ClassRefDType);
            if (!memberClassRefp || !memberClassRefp->classp()) continue;

            AstClass* nestedClassp = memberClassRefp->classp();
            if (!activeClasses.insert(nestedClassp).second) continue;

            std::vector<AstVar*> newPath = pathToClass;
            newPath.push_back(memberVarp);
            cloneNestedConstraintsRecurse(rootVarRefp, nestedClassp, newPath, targetClassp,
                                          activeClasses);
            activeClasses.erase(nestedClassp);
        }
    }

    // Get randomized variables from (std::)randomize() arguments
    // and mark AstNodeModule nodes in which they are defined
    void handleRandomizeArgument(AstNodeExpr* exprp, AstVar* const varp, const bool stdRandomize) {
        // IEEE 1800-2023 18.11: "Arguments are limited to the names of properties
        // of the calling object; expressions are not allowed."
        // However, for compatibility with other simulators, we support complex
        // expressions like obj.member[idx].field in inline randomize().
        while (exprp) {
            AstVar* randVarp = nullptr;
            if (AstMemberRef* const memberRefp = VN_CAST(exprp, MemberRef)) {
                randVarp = memberRefp->varp();
                memberRefp->access(VAccess::READWRITE);
                exprp = memberRefp->fromp();
            } else if (AstArraySel* const arraySelp = VN_CAST(exprp, ArraySel)) {
                exprp = arraySelp->fromp();
                continue;  // Skip ArraySel, continue traversing
            } else if (AstDynArraySel* const selp = VN_CAST(exprp, DynArraySel)) {
                exprp = selp->fromp();
                continue;
            } else if (AstQueueSel* const selp = VN_CAST(exprp, QueueSel)) {
                selp->v3warn(E_UNSUPPORTED,
                             "Unsupported: Queue element in 'std::randomize()' argument");
                exprp = selp->fromp();
                continue;
            } else if (AstStructSel* const structSelp = VN_CAST(exprp, StructSel)) {
                exprp = structSelp->fromp();
                continue;  // Skip StructSel, continue traversing
            } else if (AstCMethodHard* const methodp = VN_CAST(exprp, CMethodHard)) {
                exprp = methodp->fromp();
                continue;
            } else if (AstVarRef* const varrefp = VN_CAST(exprp, VarRef)) {
                randVarp = varrefp->varp();
                varrefp->user1(true);
                varrefp->access(VAccess::READWRITE);
                exprp = nullptr;
            } else {
                // All invalid and unsupported expressions should be caught in V3Width
                exprp->v3fatalSrc("Unexpected expression type in randomize() argument");
            }
            UASSERT_OBJ(randVarp, exprp, "No rand variable found");
            if (randVarp == varp) return;
            AstNode* backp = randVarp;
            while (backp && !VN_IS(backp, NodeModule)) backp = backp->backp();
            if (stdRandomize) {
                UASSERT_OBJ(backp, randVarp, "No class or module found for rand variable");
                backp->user1(IS_STD_RANDOMIZED);
            } else {
                // Inline randomized then
                UASSERT_OBJ(VN_IS(backp, Class), randVarp,
                            "No class found for inline randomized variable");
                RandomizeMode randMode = {};
                randMode.usesMode = true;
                randVarp->user1(randMode.asUQuad);
                backp->user1(IS_RANDOMIZED_INLINE);
            }
        }
    }

    // VISITORS
    void visit(AstClass* nodep) override {
        VL_RESTORER(m_classp);
        VL_RESTORER(m_modp);
        m_modp = m_classp = nodep;
        iterateChildrenConst(nodep);
        if (nodep->extendsp()) {
            // Record derived class for inheritance hierarchy tracking
            const AstClass* const basep = nodep->extendsp()->classp();
            m_baseToDerivedMap[basep].insert(nodep);
        }
    }
    void visit(AstConstraint* nodep) override {
        VL_RESTORER(m_constraintClassp);
        m_constraintClassp = m_classp;
        iterateChildrenConst(nodep);
    }
    void visit(AstNodeStmt* nodep) override {
        VL_RESTORER(m_stmtp);
        m_stmtp = nodep;
        iterateChildren(nodep);
        if (!nodep->backp()) VL_DO_DANGLING(nodep->deleteTree(), nodep);
    }
    void visit(AstNodeFTaskRef* nodep) override {
        if (nodep->classOrPackagep() && nodep->classOrPackagep()->name() == "std")
            m_stdRandCallp = nodep;
        iterateChildrenConst(nodep);
        if (nodep->name() == "rand_mode") {
            AstMethodCall* const methodCallp = VN_CAST(nodep, MethodCall);
            AstNodeExpr* const fromp = methodCallp ? methodCallp->fromp() : nullptr;
            bool valid = true;
            if (VN_IS(fromp, ArraySel)) {
                nodep->v3warn(E_UNSUPPORTED,
                              "Unsupported: 'rand_mode()' on unpacked array element");
                valid = false;
            } else if (VN_IS(fromp, StructSel)) {
                nodep->v3warn(E_UNSUPPORTED,
                              "Unsupported: 'rand_mode()' on unpacked struct element");
                valid = false;
            } else if (VN_IS(fromp, Sel)) {
                nodep->v3error("Cannot call 'rand_mode()' on packed array element");
                valid = false;
            } else if (VN_IS(fromp, DynArraySel)) {
                nodep->v3warn(E_UNSUPPORTED,
                              "Unsupported: 'rand_mode()' on dynamic array element");
                valid = false;
            } else if (VN_IS(fromp, QueueSel)) {
                nodep->v3warn(E_UNSUPPORTED, "Unsupported: 'rand_mode()' on queue element");
                valid = false;
            } else if (VN_IS(fromp, CMethodHard)) {
                fromp->v3fatalSrc("Unknown rand_mode() receiver");
            }
            if (!nodep->argsp() && VN_IS(nodep->backp(), StmtExpr)
                && !nodep->backp()->fileline()->warnIsOff(V3ErrorCode::IGNOREDRETURN)) {
                nodep->v3warn(
                    IGNOREDRETURN,
                    "Ignoring return value of non-void function (IEEE 1800-2023 13.4.1)");
                valid = false;
            }
            if (valid) {
                const RandModeTarget randModeTarget = RandModeTarget::get(fromp, m_classp);
                if ((!randModeTarget.receiverp || !randModeTarget.receiverp->isRand())
                    && !nodep->argsp()) {
                    nodep->v3error(
                        "Cannot call 'rand_mode()' as a function on non-random variable");
                    valid = false;
                } else if (!randModeTarget.classp) {
                    nodep->v3error("Cannot call 'rand_mode()' on non-random, non-class variable");
                    valid = false;
                } else if (nodep->argsp() && !VN_IS(nodep->backp(), StmtExpr)) {
                    nodep->v3error("'rand_mode()' with arguments cannot be called as a function");
                    valid = false;
                } else if (randModeTarget.receiverp && randModeTarget.receiverp->isRand()) {
                    // Called on a rand member variable
                    RandomizeMode randMode = {};
                    randMode.usesMode = true;
                    randModeTarget.receiverp->user1(randMode.asUQuad);
                } else {
                    // Called on 'this' or a non-rand class instance
                    randModeTarget.classp->foreachMember([&](AstClass*, AstVar* varp) {
                        if (!varp->isRand()) return;
                        RandomizeMode randMode = {};
                        randMode.usesMode = true;
                        varp->user1(randMode.asUQuad);
                    });
                }
            }
            if (!valid) {
                if (!nodep->argsp() && !VN_IS(nodep->backp(), StmtExpr)) {
                    nodep->replaceWith(new AstConst{nodep->fileline(), 0});
                    VL_DO_DANGLING(nodep->deleteTree(), nodep);
                } else {
                    m_stmtp->unlinkFrBack();
                }
            }
            return;
        }

        if (nodep->name() == "constraint_mode") {
            bool valid = true;
            if (nodep->argsp() && !VN_IS(nodep->backp(), StmtExpr)) {
                nodep->v3error(
                    "'constraint_mode()' with arguments cannot be called as a function");
                valid = false;
            } else if (!nodep->argsp() && VN_IS(nodep->backp(), StmtExpr)
                       && !nodep->backp()->fileline()->warnIsOff(V3ErrorCode::IGNOREDRETURN)) {
                nodep->v3warn(
                    IGNOREDRETURN,
                    "Ignoring return value of non-void function (IEEE 1800-2023 13.4.1)");
                valid = false;
            }
            AstConstraint* constrp = nullptr;
            AstClass* classp = m_classp;
            if (const AstMethodCall* const methodCallp = VN_CAST(nodep, MethodCall)) {
                if (const AstConstraintRef* const constrRefp
                    = VN_CAST(methodCallp->fromp(), ConstraintRef)) {
                    constrp = constrRefp->constrp();
                    if (constrRefp->fromp()) classp = VN_AS(constrRefp->classOrPackagep(), Class);
                } else if (AstClassRefDType* classRefDtp
                           = VN_CAST(methodCallp->fromp()->dtypep()->skipRefp(), ClassRefDType)) {
                    classp = classRefDtp->classp();
                } else {
                    nodep->v3error("Cannot call 'constraint_mode()' on a non-class variable");
                    valid = false;
                }
            }
            if (!nodep->argsp() && !constrp) {
                nodep->v3error("Cannot call 'constraint_mode()' as a function on a variable");
                valid = false;
            }
            if (valid) {
                RandomizeMode constraintMode = {};
                constraintMode.usesMode = true;
                if (constrp) {
                    constrp->user1(constraintMode.asUQuad);
                } else {
                    classp->foreachMember([=](AstClass*, AstConstraint* constrp) {
                        constrp->user1(constraintMode.asUQuad);
                    });
                }
            } else {
                if (!nodep->argsp() && !VN_IS(nodep->backp(), StmtExpr)) {
                    nodep->replaceWith(new AstConst{nodep->fileline(), 0});
                    VL_DO_DANGLING(nodep->deleteTree(), nodep);
                } else {
                    m_stmtp->unlinkFrBack();
                }
            }
            return;
        }

        if (nodep->name() != "randomize") {
            // Propagate user1 from children (same pattern as visit(AstNodeExpr*))
            if (m_constraintExprGenp || m_inStdWith) {
                // Only the arguments decide whether a call depends on rand variables. The object
                // it's called on doesn't count, so a.f() isn't marked just because 'a' is rand
                for (AstNode* const argp : nodep->argspList()) {
                    if (argp->user1()) {
                        nodep->user1(true);
                        break;
                    }
                }
            }
            return;
        }
        AstClass* classp = m_classp;
        if (const AstMethodCall* const methodCallp = VN_CAST(nodep, MethodCall)) {
            if (const AstClassRefDType* const classRefp
                = VN_CAST(methodCallp->fromp()->dtypep()->skipRefp(), ClassRefDType)) {
                classp = classRefp->classp();
            }
        }
        if (classp) {
            if (!classp->user1()) classp->user1(IS_RANDOMIZED);
            markMembers(classp);
            // Clone constraints from all IS_RANDOMIZED_GLOBAL members
            classp->foreachMember([&](AstClass* const containingClassp, AstVar* const memberVarp) {
                if (!memberVarp->rand().isRandomizable()) return;
                const AstNodeDType* const dtypep = memberVarp->dtypep()->skipRefp();
                const AstClassRefDType* const classRefp = VN_CAST(dtypep, ClassRefDType);
                if (!classRefp || !classRefp->classp()) return;
                AstClass* const memberClassp = classRefp->classp();
                if (memberClassp->user1() != IS_RANDOMIZED_GLOBAL) return;
                memberVarp->globalConstrained(true);
                // Clone constraints from this IS_RANDOMIZED_GLOBAL member class
                AstVarRef* rootVarRefp = new AstVarRef{nodep->fileline(), containingClassp,
                                                       memberVarp, VAccess::READ};
                std::vector<AstVar*> emptyPath;
                // The owning class is seeded so a cycle back to it is not cloned again
                ActiveSet activeClasses{classp, memberClassp};
                cloneNestedConstraintsRecurse(rootVarRefp, memberClassp, emptyPath, classp,
                                              activeClasses);
                // Delete the temporary VarRef created for constraint cloning
                VL_DO_DANGLING(rootVarRefp->deleteTree(), rootVarRefp);
            });
        }
        if (nodep->classOrPackagep()->name() == "std") {
            m_stdRandCallp = nullptr;
            for (AstArg* const argp : nodep->argspList()) {
                handleRandomizeArgument(argp->exprp(), nullptr, true);
            }
            return;
        }
        for (AstArg* const argp : nodep->argspList()) {
            // randomize(null): handle before IS_RANDOMIZED_INLINE so the
            // check-only path does not allocate unused __Vrandmode slots.
            if (const AstConst* const constp = VN_CAST(argp->exprp(), Const)) {
                UASSERT_OBJ(constp->num().isNull(), constp,
                            "Non-null AstConst arg to randomize() should have been "
                            "rejected by V3Width");
                // SMT pin only handles scalars; nested-class constraints don't cascade.
                const bool hasUnsupportedMember
                    = classp->existsMember([](const AstClass*, const AstVar* memberVarp) {
                          if (!memberVarp->rand().isRandomizable()) return false;
                          const AstNodeDType* const dtp = memberVarp->dtypep()->skipRefp();
                          return VN_IS(dtp, UnpackArrayDType) || VN_IS(dtp, DynArrayDType)
                                 || VN_IS(dtp, QueueDType) || VN_IS(dtp, AssocArrayDType)
                                 || VN_IS(dtp, WildcardArrayDType) || VN_IS(dtp, ClassRefDType);
                      });
                if (hasUnsupportedMember) {
                    nodep->v3warn(E_UNSUPPORTED,
                                  "Unsupported: 'randomize(null)' on class with rand "
                                  "container or class member");
                }
                continue;
            }
            classp->user1(IS_RANDOMIZED_INLINE);
            AstVar* fromVarp = nullptr;  // If nodep is a method call, this is its receiver
            if (AstMethodCall* methodCallp = VN_CAST(nodep, MethodCall)) {
                if (AstMemberRef* const memberRefp = VN_CAST(methodCallp->fromp(), MemberRef)) {
                    fromVarp = memberRefp->varp();
                } else {
                    AstVarRef* const varrefp = VN_AS(methodCallp->fromp(), VarRef);
                    fromVarp = varrefp->varp();
                }
            }
            handleRandomizeArgument(argp->exprp(), fromVarp, false);
        }
        // Re-mark members after the class became inline-randomized above.
        if (classp && classp->user1() == IS_RANDOMIZED_INLINE) markMembers(classp);
    }
    void visit(AstConstraintUnique* nodep) override {
        VL_RESTORER(m_constraintExprGenp);
        m_constraintExprGenp = nodep;
        iterateChildren(nodep);
    }
    void visit(AstConstraintExpr* nodep) override {
        VL_RESTORER(m_constraintExprGenp);
        m_constraintExprGenp = nodep;
        iterateChildrenConst(nodep);
    }
    void visit(AstConstraintIf* nodep) override {
        {
            VL_RESTORER(m_constraintExprGenp);
            m_constraintExprGenp = nodep;
            iterateConst(nodep->condp());
        }
        iterateAndNextConstNull(nodep->thensp());
        iterateAndNextConstNull(nodep->elsesp());
    }
    void visit(AstNodeVarRef* nodep) override {
        if (!m_constraintExprGenp) return;

        if (nodep->varp()->lifetime().isStatic()) m_staticRefs.emplace(nodep);

        // Mark as randomizable if: rand-declared, or listed in std::randomize() args
        if (nodep->varp()->rand().isRandomizable() && !(m_inStdWith && m_stdRandCallp)
            && !isStateStatic(nodep->varp())) {
            nodep->user1(true);
        } else if (isVarInStdRandomizeArgs(nodep->varp())) {
            nodep->user1(true);
        }
    }
    void visit(AstMemberRef* nodep) override {
        if (!m_constraintExprGenp) return;
        iterateChildrenConst(nodep);
        const bool randObject = nodep->fromp()->user1() || VN_IS(nodep->fromp(), LambdaArgRef);
        const bool randMember = nodep->varp()->rand().isRandomizable();
        const bool inStdWith = m_inStdWith && m_stdRandCallp;
        if (randObject && randMember && !inStdWith) {
            nodep->user1(true);
        } else if (inStdWith && isVarInStdRandomizeArgs(nodep->varp())) {
            nodep->user1(true);
            // Mark parent object for constraint expression visitor
            if (VN_IS(nodep->fromp(), VarRef)) nodep->fromp()->user1(true);
        }

        if (m_withp) {
            AstNode* backp = m_withp;
            while (backp->backp()) {
                if (const AstMethodCall* const callp = VN_CAST(backp, MethodCall)) {
                    AstClassRefDType* classdtypep
                        = VN_AS(callp->fromp()->dtypep()->skipRefp(), ClassRefDType);
                    nodep->user2p(classdtypep->classp());
                    break;
                }
                backp = backp->backp();
            }
        } else {
            nodep->user2p(m_modp);
        }
    }
    void visit(AstNodeModule* nodep) override {
        VL_RESTORER(m_modp);
        m_modp = nodep;
        iterateChildrenConst(nodep);
    }
    void visit(AstNodeFTask* nodep) override {
        nodep->user2p(m_modp);
        iterateChildrenConst(nodep);
    }
    void visit(AstVar* nodep) override {
        nodep->user2p(m_modp);
        if (nodep->rand().isRandomizable()) {
            checkRandTypeEligibility(nodep, nodep->dtypep(), nodep->rand().isRandC());
        }
        iterateChildrenConst(nodep);
    }
    void visit(AstWith* nodep) override {
        VL_RESTORER(m_withp);
        m_withp = nodep;
        if (m_stdRandCallp && nodep == m_stdRandCallp->withp()) m_inStdWith = true;
        iterateChildrenConst(nodep);
        m_inStdWith = false;
    }

    void visit(AstNodeExpr* nodep) override {
        iterateChildrenConst(nodep);
        if (!m_constraintExprGenp && !m_inStdWith) return;
        nodep->user1(anyOpRandDependent(nodep));
    }
    void visit(AstArg* nodep) override {
        iterateChildrenConst(nodep);
        if (!m_constraintExprGenp && !m_inStdWith) return;
        nodep->user1(nodep->exprp() && nodep->exprp()->user1());
    }
    void visit(AstDistItem* nodep) override {
        iterateChildrenConst(nodep);
        if (!m_constraintExprGenp && !m_inStdWith) return;
        nodep->user1(nodep->rangep()->user1() || nodep->weightp()->user1());
    }

    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    // CONSTRUCTORS
    explicit RandomizeMarkVisitor(AstNode* nodep) {
        // Derived classes are needed while marking constraints, so record them first
        nodep->foreach([&](AstClass* classp) {
            if (const AstClassExtends* const extendsp = classp->extendsp()) {
                m_allDerivedMap[extendsp->classp()].insert(classp);
            }
        });
        iterateConst(nodep);
        markAllDerived();
        setPackageRefs();
    }
    ~RandomizeMarkVisitor() override = default;
};

enum class CaptureMode : uint8_t {
    CAP_NO = 0x0,
    CAP_VALUE = 0x01,
    CAP_THIS = 0x02,
    CAP_F_SET_CLASSORPACKAGEP = 0x4,
    CAP_F_XREF = 0x8
};
CaptureMode operator|(CaptureMode a, CaptureMode b) {
    return static_cast<CaptureMode>(static_cast<uint8_t>(a) | static_cast<uint8_t>(b));
}
CaptureMode operator&(CaptureMode a, CaptureMode b) {
    return static_cast<CaptureMode>(static_cast<uint8_t>(a) & static_cast<uint8_t>(b));
}
CaptureMode mode(CaptureMode a) { return a & static_cast<CaptureMode>(0x3); }
bool hasFlags(CaptureMode a, CaptureMode flags) {
    return ((static_cast<uint8_t>(a) & 0xc & static_cast<uint8_t>(flags))
            == static_cast<uint8_t>(flags));
}

class CaptureVisitor final : public VNVisitor {
    AstArg* m_argsp = nullptr;  // Original references turned into arguments
    AstNodeModule* m_callerp;  // Module of the outer context (for capturing `this`)
    AstClass* m_targetp;  // Module of inner context (for symbol lookup)
    std::map<const AstVar*, AstVar*> m_varCloneMap;  // Map original var nodes to their clones
    std::set<AstNode*> m_ignore;  // Nodes to ignore for capturing
    std::unordered_set<const AstVar*> m_constraintIterators;  // Enclosing foreach loop variables
    AstVar* m_thisp = nullptr;  // Variable for outer context's object, if necessary
    const bool m_randomizesThis;  // True for randomize() in class method

    // METHODS

    bool captureVariable(FileLine* const fileline, AstNodeVarRef* varrefp, AstVar*& varp) {
        auto it = m_varCloneMap.find(varrefp->varp());
        if (it == m_varCloneMap.end()) {
            AstVar* const newVarp = varrefp->varp()->cloneTree(false);
            newVarp->fileline(fileline);
            newVarp->varType(VVarType::BLOCKTEMP);
            newVarp->funcLocal(true);
            newVarp->funcReturn(false);
            newVarp->direction(VDirection::INPUT);
            newVarp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
            m_varCloneMap.emplace(varrefp->varp(), newVarp);
            varp = newVarp;
            return true;
        }
        varp = it->second;
        return false;
    }

    template <typename T_Node>
    void fixupClassOrPackage(AstNode* memberp, T_Node refp) {
        AstNodeModule* const declClassp = VN_AS(memberp->user2p(), NodeModule);
        if (declClassp != m_targetp) refp->classOrPackagep(declClassp);
    }

    template <typename T_Node>
    bool isReferenceToInnerMember(T_Node nodep) {
        return VN_IS(nodep->fromp(), LambdaArgRef);
    }

    AstVar* importThisp(FileLine* fl) {
        if (!m_thisp) {
            AstClassRefDType* const refDTypep
                = new AstClassRefDType{fl, VN_AS(m_callerp, Class), nullptr};
            v3Global.rootp()->typeTablep()->addTypesp(refDTypep);
            m_thisp = new AstVar{fl, VVarType::BLOCKTEMP, "__Vthis", refDTypep};
            m_thisp->funcLocal(true);
            m_thisp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
            m_thisp->direction(VDirection::INPUT);
            m_argsp = AstNode::addNext(m_argsp, new AstArg{fl, "", new AstThisRef{fl, refDTypep}});
        }
        return m_thisp;
    }

    AstVar* getVar(AstVar* const varp) const {
        const auto it = m_varCloneMap.find(varp);
        if (it == m_varCloneMap.end()) return nullptr;
        if (it->second->isStdRandomizeArg()) return nullptr;
        return it->second;
    }

    CaptureMode getVarRefCaptureMode(AstNodeVarRef* varRefp) {
        AstNodeModule* const varModp = VN_AS(varRefp->varp()->user2p(), NodeModule);
        AstClass* const varClassp = VN_CAST(varModp, Class);
        AstClass* const callerClassp = VN_CAST(m_callerp, Class);

        const bool callerIsClass = callerClassp;
        const bool refIsXref = VN_IS(varRefp, VarXRef);
        const bool varIsFuncLocal = varRefp->varp()->isFuncLocal();
        const bool varHasAutomaticLifetime = varRefp->varp()->lifetime().isAutomatic();
        const bool varIsFieldOfCaller = AstClass::isClassExtendedFrom(callerClassp, varClassp);
        const bool varIsParam = varRefp->varp()->isParam();
        const bool varIsConstraintIterator = m_constraintIterators.count(varRefp->varp());
        if (refIsXref) return CaptureMode::CAP_VALUE | CaptureMode::CAP_F_XREF;
        if (varIsConstraintIterator) return CaptureMode::CAP_NO;
        if (varIsFuncLocal && varHasAutomaticLifetime) return CaptureMode::CAP_VALUE;
        if (varIsParam) return CaptureMode::CAP_VALUE;
        // Static var in function (will not be inlined, because it's in class)
        if (callerIsClass && varIsFuncLocal) return CaptureMode::CAP_VALUE;
        // Static class members don't need 'this' capture;
        // V3Class will move both the function and the member to __Vclpkg
        if (varIsFieldOfCaller && varRefp->varp()->lifetime().isStatic())
            return CaptureMode::CAP_NO;
        if (callerIsClass && varIsFieldOfCaller) return CaptureMode::CAP_THIS;
        // Static member of a different class: V3Width replaces AstMemberRef with a bare
        // AstVarRef (classOrPackagep set). Capture current value as a function argument.
        if (callerIsClass && varClassp && !varIsFieldOfCaller
            && varRefp->varp()->lifetime().isStatic())
            return CaptureMode::CAP_VALUE;
        UASSERT_OBJ(!callerIsClass, varRefp, "Invalid reference?");
        return CaptureMode::CAP_VALUE;
    }

    void captureRefByValue(AstNodeVarRef* nodep, CaptureMode capModeFlags) {
        AstVar* newVarp;
        const bool newCapture = captureVariable(nodep->fileline(), nodep, newVarp /*ref*/);
        AstNodeVarRef* const newVarRefp = newCapture ? nodep->cloneTree(false) : nullptr;
        if (!hasFlags(capModeFlags, CaptureMode::CAP_F_SET_CLASSORPACKAGEP)) {
            // Keeping classOrPackagep will cause a broken link after inlining
            nodep->classOrPackagep(nullptr);  // AstScope will figure this out
        }
        nodep->varp(newVarp);
        if (!newCapture) return;
        if (hasFlags(capModeFlags, CaptureMode::CAP_F_XREF)) {
            AstVarRef* const notXVarRefp
                = new AstVarRef{nodep->fileline(), newVarp, VAccess::READ};
            notXVarRefp->classOrPackagep(nodep->classOrPackagep());
            nodep->replaceWith(notXVarRefp);
            VL_DO_DANGLING(nodep->deleteTree(), nodep);
            nodep = notXVarRefp;
        }
        m_ignore.emplace(nodep);
        m_argsp = AstNode::addNext(m_argsp, new AstArg{nodep->fileline(), "", newVarRefp});
    }

    void captureRefByThis(AstNodeVarRef* nodep, CaptureMode /*capModeFlags*/) {
        AstVar* const thisp = importThisp(nodep->fileline());
        AstVarRef* const thisRefp = new AstVarRef{nodep->fileline(), thisp, nodep->access()};
        thisRefp->user1(true);
        m_ignore.emplace(thisRefp);
        AstMemberRef* const memberRefp
            = new AstMemberRef{nodep->fileline(), thisRefp, nodep->varp()};
        // Propagate random-dependence marking only for randomize() in class method
        if (nodep->user1() && m_randomizesThis) memberRefp->user1(true);
        memberRefp->user2p(m_targetp);
        nodep->replaceWith(memberRefp);
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
        m_ignore.emplace(memberRefp);
    }

    // VISITORS

    void visit(AstConstraintForeach* const nodep) override {
        // Loop variables are local to the foreach constraint, so are never captured
        VL_RESTORER_COPY(m_constraintIterators);
        for (AstNode* const elemp : nodep->headerp()->elementspList()) {
            if (const AstVar* const varp = VN_CAST(elemp, Var))
                m_constraintIterators.emplace(varp);
        }
        iterateChildren(nodep);
    }
    void visit(AstNodeVarRef* nodep) override {
        if (m_ignore.count(nodep)) return;
        m_ignore.emplace(nodep);
        UASSERT_OBJ(nodep->varp(), nodep, "Variable unlinked");
        if (nodep->varp()->isStdRandomizeArg()) return;
        const CaptureMode capMode = getVarRefCaptureMode(nodep);
        if (mode(capMode) == CaptureMode::CAP_NO) return;
        if (mode(capMode) == CaptureMode::CAP_VALUE) captureRefByValue(nodep, capMode);
        if (mode(capMode) == CaptureMode::CAP_THIS) captureRefByThis(nodep, capMode);
    }
    void visit(AstNodeFTaskRef* nodep) override {
        if (m_ignore.count(nodep)) {
            iterateChildren(nodep);
            return;
        }
        m_ignore.emplace(nodep);
        UASSERT_OBJ(nodep->taskp(), nodep, "Task unlinked");
        // We assume that constraint targets are not referenced this way.
        if (VN_IS(nodep, MethodCall) || VN_IS(nodep, New)) {
            m_ignore.emplace(nodep);
            iterateChildren(nodep);
            return;
        }
        AstClass* const classp = VN_CAST(nodep->taskp()->user2p(), Class);
        if ((classp == m_callerp) && VN_IS(m_callerp, Class)) {
            AstArg* const argsp = nodep->argsp();
            if (argsp) argsp->unlinkFrBackWithNext();
            AstVar* const thisp = importThisp(nodep->fileline());
            AstVarRef* const thisRefp = new AstVarRef{
                nodep->fileline(), thisp, nodep->isPure() ? VAccess::READ : VAccess::READWRITE};
            m_ignore.emplace(thisRefp);
            AstMethodCall* const methodCallp
                = new AstMethodCall{nodep->fileline(), thisRefp, thisp->name(), argsp};
            methodCallp->taskp(nodep->taskp());
            methodCallp->dtypep(nodep->dtypep());
            nodep->replaceWith(methodCallp);
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
            // Arguments are captured when the replacement is iterated
            m_ignore.emplace(methodCallp);
            return;
        }
        iterateChildren(nodep);
    }
    void visit(AstMemberRef* nodep) override {
        if (!isReferenceToInnerMember(nodep)) {
            iterateChildren(nodep);
            // Selecting from an object that is no longer random-dependent after capture
            if (!nodep->fromp()->user1()) nodep->user1(false);
            return;
        }
        AstVarRef* const varRefp
            = new AstVarRef{nodep->fileline(), nodep->varp(), nodep->access()};
        fixupClassOrPackage(nodep->varp(), varRefp);
        varRefp->user1(nodep->user1());
        nodep->replaceWith(varRefp);
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
        m_ignore.emplace(varRefp);
    }
    void visit(AstMethodCall* nodep) override {
        if (!isReferenceToInnerMember(nodep) || m_ignore.count(nodep)) {
            iterateChildren(nodep);
            return;
        }
        AstArg* const argsp = nodep->argsp();
        if (argsp) argsp->unlinkFrBackWithNext();
        AstNodeFTaskRef* taskRefp = nullptr;
        if (AstTask* const taskp = VN_CAST(nodep->taskp(), Task)) {
            taskRefp = new AstTaskRef{nodep->fileline(), taskp, argsp};
        } else if (AstFunc* const taskp = VN_CAST(nodep->taskp(), Func)) {
            taskRefp = new AstFuncRef{nodep->fileline(), taskp, argsp};
        } else {
            nodep->v3fatalSrc("Node needs to point to regular method");
        }
        fixupClassOrPackage(nodep->taskp(), taskRefp);
        taskRefp->user1(nodep->user1());
        nodep->replaceWith(taskRefp);
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
        m_ignore.emplace(taskRefp);
    }
    void visit(AstNodeExpr* nodep) override {
        iterateChildren(nodep);
        // Recompute random-dependence, as capturing may have changed the children's marking
        nodep->user1(anyOpRandDependent(nodep));
    }
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    explicit CaptureVisitor(AstNode* const nodep, AstNodeModule* callerp, AstClass* const targetp,
                            bool randomizesThis = false)
        : m_callerp{callerp}
        , m_targetp{targetp}
        , m_randomizesThis{randomizesThis} {
        iterateAndNextNull(nodep);
    }

    // PUBLIC METHODS

    AstArg* getArgs() const { return m_argsp; }
    AstVar* getThisp() const { return m_thisp; }

    void addFunctionArguments(AstNodeFTask* funcp) const {
        for (AstArg* const argp : VNList<AstArg>{getArgs()}) {
            if (AstNodeVarRef* varrefp = VN_CAST(argp->exprp(), NodeVarRef)) {
                if ((varrefp->classOrPackagep() == m_callerp) || VN_IS(varrefp, VarXRef)) {
                    // Keeping classOrPackagep will cause a broken link after inlining
                    varrefp->classOrPackagep(nullptr);
                }
                funcp->addDeclsp(getVar(varrefp->varp()));
            } else {
                UASSERT_OBJ(VN_IS(argp->exprp(), ThisRef), argp->exprp(), "Wrong arg expression");
                funcp->addDeclsp(m_thisp);
            }
        }
    }
};

//######################################################################
// Visitor that defines a randomize method where needed

class RandomizeVisitor final : public VNVisitor {
    // NODE STATE
    // Cleared on Netlist
    //  AstClass::user1()       -> bool.  Set true to indicate needs randomize processing
    //  AstVar::user2p()        -> AstNodeModule*. Pointer to containing module
    //  AstNodeFTask::user2p()  -> AstNodeModule*. Pointer to containing module
    //  AstEnumDType::user2()   -> AstVarRef*. Reference to table with enum values, to clone
    //  AstClass::user2p()      -> AstVar*.  Rand mode state variable
    //  AstVar::user3()         -> bool. Handled in constraints (skipped by __VBasicRand)
    //  AstClass::user4p()      -> AstVar*.  Constraint mode state variable
    //  AstNodeFTaskRef::user4() -> bool.  Processed
    //  Other user3/user4 fields are used by the solver back-end, see V3SolverSmt.cpp
    //  AstMemberRef::user2p()  -> AstNodeModule*. Pointer to containing module
    // VNUser1InUse    m_inuser1;      (Allocated for use in RandomizeMarkVisitor)
    // VNUser2InUse    m_inuser2;      (Allocated for use in RandomizeMarkVisitor)
    const VNUser3InUse m_inuser3;
    const VNUser4InUse m_inuser4;

    // STATE
    V3UniqueNames m_inlineUniqueNames;  // For generating unique function names
    V3UniqueNames m_randArrayUniqueNames{"__Vrandarr"};  // Random array loop indices
    V3UniqueNames m_modeUniqueNames{"__Vmode"};  // For generating unique rand/constraint
                                                 // mode state var names
    V3UniqueNames m_inlineUniqueStdName{"__VStdrand"};
    V3UniqueNames m_uniqueNames;  // Unique names of temporaries, and of blocks holding them
    VMemberMap m_memberMap;  // Member names cached for fast lookup
    AstNodeModule* m_modp = nullptr;  // Current module
    std::unordered_map<AstNodeModule*, AstVar*> m_stdMap;  // Map from module/class to AST Var
    AstNodeFTask* m_ftaskp = nullptr;  // Current function/task
    AstNodeStmt* m_stmtp = nullptr;  // Current statement
    AstDynArrayDType* m_dynarrayDtp = nullptr;  // Dynamic array type (for rand mode)
    int m_randCaseNum = 0;  // Randcase number within a module for var naming
    std::map<std::string, AstCDType*> m_randcDtypes;  // RandC data type deduplication
    // randcStatep() results, by class and randc variable
    std::map<std::pair<const AstClass*, const AstVar*>, AstVar*> m_randcStates;
    AstConstraint* m_constraintp = nullptr;  // Current constraint
    // Per-handle-type pre/post virtual wrapper presence
    std::map<AstClass*, std::pair<bool, bool>> m_prePostWrap;
    // Classes extending each class, directly or not, filled on first use
    std::map<const AstClass*, std::vector<AstClass*>> m_subclasses;
    bool m_subclassesFilled = false;  // m_subclasses is filled
    ActiveSet m_activeClasses;  // Classes currently building randomize()
    RandModeVars m_modeVars;  // Static rand_mode/constraint_mode state vars per class
    const std::unique_ptr<V3SolverLowering> m_solverp;  // Constraint solver lowering

    // METHODS
    // Check if two nodes are semantically equivalent (not pointer equality):
    static bool isSimilarNode(const AstNodeExpr* withExprp, const AstNodeExpr* argExprp) {
        // VarRef: compare variable pointers
        if (VN_IS(argExprp, VarRef) && VN_IS(withExprp, VarRef)) {
            return VN_AS(withExprp, VarRef)->varp() == VN_AS(argExprp, VarRef)->varp();
        }
        // MemberRef: compare object and member (obj.y)
        if (VN_IS(argExprp, MemberRef) && VN_IS(withExprp, MemberRef)) {
            const AstMemberRef* const withRefp = VN_AS(withExprp, MemberRef);
            const AstMemberRef* const argRefp = VN_AS(argExprp, MemberRef);
            if (withRefp->varp() != argRefp->varp()) return false;
            // Recursively compare the base object expression
            return isSimilarNode(withRefp->fromp(), argRefp->fromp());
        }
        // ArraySel: compare array base and index (arr[i])
        if (VN_IS(argExprp, ArraySel) && VN_IS(withExprp, ArraySel)) {
            const AstArraySel* const withASp = VN_AS(withExprp, ArraySel);
            const AstArraySel* const argASp = VN_AS(argExprp, ArraySel);
            // Before checking Sel type index, check if both are Const
            if (VN_IS(withASp->bitp(), Const) && VN_IS(argASp->bitp(), Const)) {
                const AstConst* const withIdxp = VN_AS(withASp->bitp(), Const);
                const AstConst* const argIdxp = VN_AS(argASp->bitp(), Const);
                return isSimilarNode(withASp->fromp(), argASp->fromp())
                       && withIdxp->num().isCaseEq(argIdxp->num());
            }
            // Index must be Sel type, extract VarRef using fromp()
            if (!VN_IS(withASp->bitp(), Sel) || !VN_IS(argASp->bitp(), Sel)) return false;
            const AstNodeExpr* const withIdxp = VN_AS(withASp->bitp(), Sel)->fromp();
            const AstNodeExpr* const argIdxp = VN_AS(argASp->bitp(), Sel)->fromp();
            return isSimilarNode(withASp->fromp(), argASp->fromp())
                   && isSimilarNode(withIdxp, argIdxp);
        }
        return false;
    }
    AstVar* createStdRandomGenerator(AstNodeModule* const modp) {
        auto it = m_stdMap.find(modp);
        if (it == m_stdMap.end()) {
            AstVar* const stdgenp
                = new AstVar{modp->fileline(), VVarType::MEMBER, "stdrand",
                             modp->findBasicDType(VBasicDTypeKwd::RANDOM_STDGENERATOR)};
            stdgenp->fileline()->warnOff(V3ErrorCode::IMPURE, true);
            modp->addStmtsp(stdgenp);
            m_stdMap.emplace(modp, stdgenp);
            return stdgenp;
        }
        return it->second;
    }
    AstVar* getCreateRandModeVar(AstClass* const classp) {
        if (classp->user2p()) return VN_AS(classp->user2p(), Var);
        if (AstClassExtends* const extendsp = classp->extendsp()) {
            return getCreateRandModeVar(extendsp->classp());
        }
        AstVar* const randModeVarp = createModeVar(classp, "__Vrandmode");
        classp->user2p(randModeVarp);
        return randModeVarp;
    }
    AstVar* getCreateConstraintModeVar(AstClass* const classp) {
        if (classp->user4p()) return VN_AS(classp->user4p(), Var);
        if (AstClassExtends* const extendsp = classp->extendsp()) {
            return getCreateConstraintModeVar(extendsp->classp());
        }
        AstVar* const constraintModeVarp = createModeVar(classp, "__Vconstraintmode");
        classp->user4p(constraintModeVarp);
        return constraintModeVarp;
    }
    static AstVar* getConstraintModeVar(AstClass* const classp) {
        return RandModeVars::constraintModeVarp(classp);
    }
    AstVar* getCreateStaticConstraintModeVar(AstClass* const classp) {
        if (AstVar* const staticModeVarp = m_modeVars.staticConstraintModeVarp(classp)) {
            return staticModeVarp;
        }
        if (AstClassExtends* const extendsp = classp->extendsp()) {
            return getCreateStaticConstraintModeVar(extendsp->classp());
        }
        AstVar* const staticModeVarp = createStaticModeVar(classp, "__Vstaticconstraintmode");
        m_modeVars.addStaticConstraintModeVar(classp, staticModeVarp);
        return staticModeVarp;
    }
    AstVar* getStaticConstraintModeVar(AstClass* const classp) {
        return m_modeVars.staticConstraintModeVarp(classp);
    }
    AstVar* getCreateStaticRandModeVar(AstClass* const classp) {
        if (AstVar* const staticModeVarp = m_modeVars.staticRandModeVarp(classp)) {
            return staticModeVarp;
        }
        if (AstClassExtends* const extendsp = classp->extendsp()) {
            return getCreateStaticRandModeVar(extendsp->classp());
        }
        AstVar* const staticModeVarp = createStaticModeVar(classp, "__Vstaticrandmode");
        m_modeVars.addStaticRandModeVar(classp, staticModeVarp);
        return staticModeVarp;
    }
    AstVar* getStaticRandModeVar(AstClass* const classp) {
        return m_modeVars.staticRandModeVarp(classp);
    }
    AstVar* createModeVar(AstClass* const classp, const char* const name) {
        FileLine* const fl = classp->fileline();
        if (!m_dynarrayDtp) {
            m_dynarrayDtp = new AstDynArrayDType{
                fl, v3Global.rootp()->typeTablep()->findBitDType()->dtypep()};
            m_dynarrayDtp->dtypep(m_dynarrayDtp);
            v3Global.rootp()->typeTablep()->addTypesp(m_dynarrayDtp);
        }
        // MEMBER, not MODULETEMP, so V3Localize does not localize it into new().
        AstVar* const modeVarp = new AstVar{fl, VVarType::MEMBER, name, m_dynarrayDtp};
        modeVarp->user2p(classp);
        classp->addMembersp(modeVarp);
        return modeVarp;
    }
    AstVar* createStaticModeVar(AstClass* const classp, const char* const name) {
        // Create a static variable that will be shared across all instances.
        // By setting lifetime to STATIC_EXPLICIT, V3Class will move this to the class package.
        FileLine* const fl = classp->fileline();
        if (!m_dynarrayDtp) {
            m_dynarrayDtp = new AstDynArrayDType{
                fl, v3Global.rootp()->typeTablep()->findBitDType()->dtypep()};
            m_dynarrayDtp->dtypep(m_dynarrayDtp);
            v3Global.rootp()->typeTablep()->addTypesp(m_dynarrayDtp);
        }
        AstVar* const modeVarp = new AstVar{fl, VVarType::MODULETEMP, name, m_dynarrayDtp};
        modeVarp->lifetime(VLifetime::STATIC_EXPLICIT);
        // Note: user2p is set to classp here. V3Scope will later update varScopep
        // to point to the package scope when the variable is moved by V3Class.
        modeVarp->user2p(classp);
        classp->addMembersp(modeVarp);
        // Register so findStaticRandModeVarMember sees it through the already
        // scanned member cache
        m_memberMap.insert(classp, modeVarp);
        return modeVarp;
    }
    void createRandomizeClassVars(AstNetlist* const netlistp) {
        // Defer init to one emission per root with max descendant count;
        // super.new() runs Base ctor before Derived can resize the static array.
        std::map<AstClass*, uint32_t> rootStaticRandModeCount;
        netlistp->foreach([this, &rootStaticRandModeCount](AstClass* const classp) {
            bool hasConstraints = false;
            uint32_t randModeCount = 0;
            uint32_t staticRandModeCount = 0;
            uint32_t constraintModeCount = 0;
            uint32_t staticConstraintModeCount = 0;
            classp->foreachMember([&](AstClass*, AstNode* memberp) {
                // SystemVerilog only allows single inheritance, so we don't need to worry about
                // index overlap. If the index > 0, it's already been set.
                if (AstConstraint* const constrp = VN_CAST(memberp, Constraint)) {
                    hasConstraints = true;
                    RandomizeMode constraintMode = {.asUQuad = memberp->user1()};
                    if (!constraintMode.usesMode) return;
                    if (constraintMode.index == 0) {
                        // Use separate index counters for static vs non-static constraints
                        if (constrp->isStatic()) {
                            constraintMode.index = staticConstraintModeCount++;
                        } else {
                            constraintMode.index = constraintModeCount++;
                        }
                        memberp->user1(constraintMode.asUQuad);
                    } else {
                        if (constrp->isStatic()) {
                            staticConstraintModeCount = constraintMode.index + 1;
                        } else {
                            constraintModeCount = constraintMode.index + 1;
                        }
                    }
                } else if (AstVar* const varp = VN_CAST(memberp, Var)) {
                    RandomizeMode randMode = {.asUQuad = memberp->user1()};
                    if (!randMode.usesMode) return;
                    const bool isStaticVar = varp->lifetime().isStatic();
                    if (randMode.index == 0) {
                        if (isStaticVar) {
                            randMode.index = staticRandModeCount++;
                        } else {
                            randMode.index = randModeCount++;
                        }
                        memberp->user1(randMode.asUQuad);
                    } else {
                        if (isStaticVar) {
                            staticRandModeCount = randMode.index + 1;
                        } else {
                            randModeCount = randMode.index + 1;
                        }
                    }
                }
            });
            // Also account for rand_mode indices from globalConstrained sub-objects.
            // When constraints from sub-objects are flattened into this class's constraint
            // setup functions, the generated code references this->__Vrandmode.at(index).
            // We must ensure this class's __Vrandmode is initialized to cover those indices.
            {
                std::function<void(AstClass*)> findSubObjRandModes = [&](AstClass* subClassp) {
                    subClassp->foreachMember([&](AstClass*, AstNode* subMemberp) {
                        if (AstVar* const subVarp = VN_CAST(subMemberp, Var)) {
                            const RandomizeMode rm = {.asUQuad = subVarp->user1()};
                            if (!rm.usesMode) return;
                            // Static rand vars index into their own class's static
                            // rand mode array, not into the outer __Vrandmode.
                            if (subVarp->lifetime().isStatic()) return;
                            const uint32_t needed = rm.index + 1;
                            if (needed > randModeCount) randModeCount = needed;
                        }
                    });
                };
                classp->foreachMember([&](AstClass*, AstVar* memberVarp) {
                    if (!memberVarp->globalConstrained()) return;
                    const AstNodeDType* const dtypep = memberVarp->dtypep()->skipRefp();
                    const AstClassRefDType* const classRefp = VN_CAST(dtypep, ClassRefDType);
                    if (!classRefp) return;
                    findSubObjRandModes(classRefp->classp());
                });
            }
            if (hasConstraints) m_solverp->prepareClass(classp);
            if (randModeCount > 0) {
                AstVar* const randModeVarp = getCreateRandModeVar(classp);
                makeModeInit(randModeVarp, classp, randModeCount);
            }
            if (constraintModeCount > 0) {
                AstVar* const constraintModeVarp = getCreateConstraintModeVar(classp);
                makeModeInit(constraintModeVarp, classp, constraintModeCount);
            }
            if (staticConstraintModeCount > 0) {
                AstVar* const staticConstraintModeVarp = getCreateStaticConstraintModeVar(classp);
                makeStaticModeInit(staticConstraintModeVarp, classp, staticConstraintModeCount);
            }
            if (staticRandModeCount > 0) {
                getCreateStaticRandModeVar(classp);
                AstClass* rootp = classp;
                while (AstClassExtends* const ep = rootp->extendsp()) rootp = ep->classp();
                uint32_t& slot = rootStaticRandModeCount[rootp];
                if (staticRandModeCount > slot) slot = staticRandModeCount;
            }
        });
        for (const auto& kv : rootStaticRandModeCount) emitRootStaticModeInit(kv.first, kv.second);
    }
    void emitRootStaticModeInit(AstClass* const rootp, const uint32_t count) {
        AstVar* const staticRandModeVarp = m_modeVars.staticRandModeVarp(rootp);
        UASSERT_OBJ(staticRandModeVarp, rootp, "Root must have a static rand-mode var");
        makeStaticModeInit(staticRandModeVarp, rootp, count);
    }
    void makeModeInit(AstVar* modeVarp, AstClass* classp, uint32_t modeCount) {
        AstNodeModule* const modeVarModp = VN_AS(modeVarp->user2p(), NodeModule);
        FileLine* const fl = modeVarp->fileline();
        AstVar* const oldSizeVarp = new AstVar{
            fl, VVarType::BLOCKTEMP, m_uniqueNames.get("__VoldSize"), modeVarp->findUInt32DType()};
        oldSizeVarp->funcLocal(true);
        oldSizeVarp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
        AstCMethodHard* const oldSizep
            = new AstCMethodHard{fl, new AstVarRef{fl, modeVarModp, modeVarp, VAccess::READ},
                                 VCMethod::DYN_SIZE, nullptr};
        oldSizep->dtypeSetUInt32();
        AstCMethodHard* const dynarrayNewp
            = new AstCMethodHard{fl, new AstVarRef{fl, modeVarModp, modeVarp, VAccess::WRITE},
                                 VCMethod::DYN_RESIZE, new AstConst{fl, modeCount}};
        dynarrayNewp->dtypeSetVoid();
        AstNodeFTask* const ctorNewp = VN_AS(m_memberMap.findMember(classp, "new"), NodeFTask);
        UASSERT_OBJ(ctorNewp, classp, "No new() in class");
        // Preserve inherited modes set by super.new() and initialize only newly added entries.
        ctorNewp->addDeclsp(oldSizeVarp);
        AstNodeStmt* const initFirstp
            = new AstAssign{fl, new AstVarRef{fl, oldSizeVarp, VAccess::WRITE}, oldSizep};
        initFirstp->addNext(dynarrayNewp->makeStmt());
        initFirstp->addNext(makeModeSetLoop(
            fl, new AstVarRef{fl, modeVarModp, modeVarp, VAccess::WRITE}, new AstConst{fl, 1},
            true, new AstVarRef{fl, oldSizeVarp, VAccess::READ}));
        // Prepend init code before user statements in constructor body, but after
        // super.new(). This ensures that user's constraint_mode() or rand_mode() calls in the
        // constructor execute after mode arrays are initialized.
        for (AstNode* const stmtp : ctorNewp->stmtspList()) {
            if (const AstStmtExpr* const sep = VN_CAST(stmtp, StmtExpr)) {
                if (VN_IS(sep->exprp(), New)) continue;  // Skip super.new()
            }
            // Found first user statement - insert init code before it
            stmtp->addHereThisAsNext(initFirstp);
            return;
        }
        // No user statements (empty constructor or only super.new)
        ctorNewp->addStmtsp(initFirstp);
    }
    void makeStaticModeInit(AstVar* modeVarp, AstClass* classp, uint32_t modeCount) {
        // For static constraint mode, we need lazy initialization since it's shared across
        // instances. Generate: if (size() == 0) { resize(N); set all to 1; }
        AstNodeModule* const modeVarModp = VN_AS(modeVarp->user2p(), NodeModule);
        FileLine* const fl = modeVarp->fileline();

        // Build the condition: size() == 0
        AstCMethodHard* const sizep
            = new AstCMethodHard{fl, new AstVarRef{fl, modeVarModp, modeVarp, VAccess::READ},
                                 VCMethod::DYN_SIZE, nullptr};
        sizep->dtypeSetUInt32();
        AstEq* const condp = new AstEq{fl, sizep, new AstConst{fl, 0}};

        // Build the then-block: resize and set all to 1
        AstCMethodHard* const dynarrayNewp
            = new AstCMethodHard{fl, new AstVarRef{fl, modeVarModp, modeVarp, VAccess::WRITE},
                                 VCMethod::DYN_RESIZE, new AstConst{fl, modeCount}};
        dynarrayNewp->dtypeSetVoid();
        AstNodeStmt* const thenStmtsp = dynarrayNewp->makeStmt();
        thenStmtsp->addNext(
            makeModeSetLoop(fl, new AstVarRef{fl, modeVarModp, modeVarp, VAccess::WRITE},
                            new AstConst{fl, 1}, true));

        // Build the if statement
        AstIf* const ifp = new AstIf{fl, condp, thenStmtsp};

        // Add to new() constructor
        AstNodeFTask* const newp = VN_AS(m_memberMap.findMember(classp, "new"), NodeFTask);
        UASSERT_OBJ(newp, classp, "No new() in class");
        newp->addStmtsp(ifp);
    }
    AstBegin* makeModeSetLoop(FileLine* const fl, AstNodeExpr* const lhsp, AstNodeExpr* const rhsp,
                              bool inTask, AstNodeExpr* const startp = nullptr) {
        AstVar* const iterVarp = new AstVar{fl, VVarType::BLOCKTEMP, "i", lhsp->findUInt32DType()};
        iterVarp->funcLocal(inTask);
        iterVarp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
        AstCMethodHard* const sizep = new AstCMethodHard{fl, lhsp, VCMethod::DYN_SIZE, nullptr};
        sizep->dtypeSetUInt32();
        AstDynArraySel* const setp = new AstDynArraySel{
            fl, lhsp->cloneTree(false), new AstVarRef{fl, iterVarp, VAccess::READ}};
        setp->dtypeSetUInt32();
        AstNodeStmt* const stmtsp = new AstAssign{fl, new AstVarRef{fl, iterVarp, VAccess::WRITE},
                                                  startp ? startp : new AstConst{fl, 0}};

        AstLoop* const loopp = new AstLoop{fl};
        stmtsp->addNext(loopp);
        loopp->addStmtsp(new AstLoopTest{
            fl, loopp, new AstLt{fl, new AstVarRef{fl, iterVarp, VAccess::READ}, sizep}});
        loopp->addStmtsp(new AstAssign{fl, setp, rhsp});
        loopp->addStmtsp(new AstAssign{
            fl, new AstVarRef{fl, iterVarp, VAccess::WRITE},
            new AstAdd{fl, new AstConst{fl, 1}, new AstVarRef{fl, iterVarp, VAccess::READ}}});
        AstBegin* const beginp = new AstBegin{fl, m_uniqueNames.get("__VrandBlock"), stmtsp, true};
        beginp->addDeclsp(iterVarp);
        return beginp;
    }
    void addTempVarsp(AstVar* varsp) {
        for (AstVar* const varp : VNList<AstVar>{varsp}) {
            if (m_ftaskp) {
                varp->funcLocal(true);
            } else {
                varp->varType(VVarType::MODULETEMP);
                varp->lifetime(VLifetime::STATIC_EXPLICIT);
            }
        }
        if (!m_ftaskp) {
            m_modp->addStmtsp(varsp);
        } else {
            m_ftaskp->prependDeclsp(varsp);
        }
    }
    AstNodeStmt* wrapIfRandMode(AstClass* classp, AstVar* const varp, AstNodeStmt* stmtp) {
        const RandomizeMode rmode = {.asUQuad = varp->user1()};
        AstVar* const modeVarp = varp->lifetime().isStatic() ? getStaticRandModeVar(classp)
                                                             : RandModeVars::randModeVarp(classp);
        return RandModeVars::wrapIfMode(rmode, modeVarp, stmtp);
    }
    AstVarRef* enumValueTabRefp(AstEnumDType* nodep) {
        // Return a reference to a constant table of the values of the given enum. The reference
        // is cached, so the table is built only once.
        if (nodep->user2p()) return VN_AS(nodep->user2p(), VarRef)->cloneTree(false);
        UINFO(9, "Construct enum value table " << nodep);
        AstNodeArrayDType* const vardtypep = new AstUnpackArrayDType{
            nodep->fileline(), nodep->dtypep(),
            new AstRange{nodep->fileline(), static_cast<int>(nodep->itemCount()) - 1, 0}};
        v3Global.rootp()->typeTablep()->addTypesp(vardtypep);
        AstConsArray* const consp = new AstConsArray{nodep->fileline(), vardtypep};
        UASSERT_OBJ(nodep->itemsp(), nodep, "Enum without items");
        uint64_t index = 0;
        for (AstEnumItem* const itemp : nodep->itemspList()) {
            AstConst* const vconstp = VN_AS(itemp->valuep(), Const);
            UASSERT_OBJ(vconstp, nodep, "Enum item without constified value");
            consp->valuep(index++, vconstp->cloneTree(false));
        }
        // Share identical tables via the constant pool
        AstVarRef* const refp = V3ConstPool::find(consp);
        VL_DO_DANGLING(consp->deleteTree(), consp);  // V3ConstPool::find clones it
        pushDeletep(refp);  // Deleted with the visitor - always cloned
        nodep->user2p(refp);
        return refp->cloneTree(false);
    }

    AstCDType* findVlRandCDType(FileLine* const fl, uint64_t items) {
        // For 8 items we need to have a 9 item LFSR so items is max count
        // width(items) = log2(items) + 1
        const std::string type = AstCDType::typeToHold(V3Number::log2bQuad(items) + 1);
        const std::string name = "VlRandC<" + type + ", " + cvtToStr(items) + "ULL>";
        // Create or reuse (to avoid duplicates) randomization object dtype
        const auto pair = m_randcDtypes.emplace(name, nullptr);
        if (pair.second) {
            AstCDType* const newp = new AstCDType{fl, name};
            v3Global.rootp()->typeTablep()->addTypesp(newp);
            pair.first->second = newp;
        }
        return pair.first->second;
    }

    AstVar* newRandcVarsp(AstVar* const varp, AstClass* const classp) {
        // Might be called multiple times on same var, if var is referenced in class extends,
        // If so, each is randomized separately, so the select lands in the extending class

        // If a randc, make a VlRandC object to hold the state
        if (!varp->isRandC()) return nullptr;

        uint64_t items = 0;
        if (AstEnumDType* const enumDtp
            = VN_CAST(varp->dtypep()->skipRefToEnump(true), EnumDType)) {
            items = static_cast<uint64_t>(enumDtp->itemCount());
        } else if (AstBasicDType* const basicp = varp->dtypep()->skipRefp()->basicp()) {
            if (basicp->width() > 32) {
                // Real/chandle/string/event are rejected by type upstream already;
                // an over-width integral type isn't, so still needs its own message.
                if (!V3Error::errorCount()) {
                    varp->v3error("Maximum implemented width for randc is 32 bits, "
                                  << varp->prettyNameQ() << " is " << basicp->width() << " bits");
                }
                varp->rand(VRandAttr::RAND);
                return nullptr;
            }
            items = 1ULL << basicp->width();
        } else if (AstStructDType* const dtp = VN_CAST(varp->dtypep()->skipRefp(), StructDType)) {
            UASSERT_OBJ(!dtp->packed(), dtp, "skipRef should have hidden packed before got here");
            dtp->v3error("Unpacked structs shall not be declared as randc"
                         " (IEEE 1800-2023 18.4)");
            return nullptr;
        } else {
            // Only remaining possibility: an object handle, virtual interface,
            // or unpacked union declared randc -- checkRandTypeEligibility()
            // already rejected each of those with its own error, earlier in
            // this same pass, before newRandcVarsp() ever runs on this var.
            UASSERT_OBJ(V3Error::errorCount(), varp, "Unexpected randc variable dtype");
            return nullptr;
        }
        AstCDType* const newdtp = findVlRandCDType(varp->fileline(), items);
        AstVar* const newp
            = new AstVar{varp->fileline(), VVarType::MEMBER, varp->name() + "__Vrandc", newdtp};
        newp->isInternal(true);
        classp->addMembersp(newp);
        UINFO(9, "created " << varp);
        return newp;
    }
    // The VlRandC state that the randomize() of classp uses for the randc variable varp
    AstVar* randcStatep(AstVar* const varp, AstClass* const classp) {
        const auto pair = m_randcStates.emplace(std::make_pair(classp, varp), nullptr);
        if (pair.second) pair.first->second = newRandcVarsp(varp, classp);
        return pair.first->second;
    }
    AstNodeStmt* createArrayForeachLoop(FileLine* const fl, AstNodeDType* const dtypep,
                                        AstNodeExpr* exprp, AstVar* const outputVarp) {
        return newArrayForeachp(fl, dtypep, exprp, [&](AstNodeExpr* const elemp) {
            return newRandStmtsp(fl, elemp, nullptr, outputVarp);
        });
    }
    // Return a foreach over the array exprp, of type dtypep, whose body is what newBodyp
    // returns for an element of the array
    AstForeach* newArrayForeachp(FileLine* const fl, AstNodeDType* const dtypep,
                                 AstNodeExpr* exprp,
                                 const std::function<AstNodeStmt*(AstNodeExpr*)>& newBodyp) {
        AstNodeDType* tempDTypep = dtypep;
        AstVar* randLoopIndxp = nullptr;
        auto createLoopIndex = [&](AstNodeDType* tempDTypep) {
            if (VN_IS(tempDTypep, AssocArrayDType)) {
                return new AstVar{fl, VVarType::VAR, m_randArrayUniqueNames.get(""),
                                  VN_AS(tempDTypep, AssocArrayDType)->keyDTypep()};
            }
            if (VN_IS(tempDTypep, WildcardArrayDType)) {
                return new AstVar{fl, VVarType::VAR, m_randArrayUniqueNames.get(""),
                                  dtypep->findStringDType()};
            }
            return new AstVar{fl, VVarType::VAR, m_randArrayUniqueNames.get(""),
                              dtypep->findBasicDType(VBasicDTypeKwd::UINT32)};
        };
        AstNodeExpr* tempElementp = nullptr;
        while (tempDTypep->isNonPackedArray()) {
            AstVar* const newRandLoopIndxp = createLoopIndex(tempDTypep);
            randLoopIndxp = AstNode::addNext(randLoopIndxp, newRandLoopIndxp);
            AstNodeExpr* const tempExprp = tempElementp ? tempElementp : exprp;
            AstVarRef* const tempRefp = new AstVarRef{fl, newRandLoopIndxp, VAccess::READ};
            if (VN_IS(tempDTypep, DynArrayDType)) {
                tempElementp = new AstDynArraySel{fl, tempExprp, tempRefp};
            } else if (VN_IS(tempDTypep, UnpackArrayDType)) {
                AstNodeArrayDType* const aryDTypep = VN_CAST(tempDTypep, NodeArrayDType);
                // Adjust the bitp to ensure it covers all possible indices
                tempElementp = new AstArraySel{
                    fl, tempExprp,
                    new AstSel{
                        fl,
                        new AstSub{fl, tempRefp,
                                   new AstConst{fl, static_cast<uint32_t>(aryDTypep->lo())}},
                        new AstConst{fl, 0}, V3Number::log2b(aryDTypep->hi()) + 1}};
            } else if (VN_IS(tempDTypep, AssocArrayDType)) {
                tempElementp = new AstAssocSel{fl, tempExprp, tempRefp};
            } else if (VN_IS(tempDTypep, WildcardArrayDType)) {
                tempElementp = new AstWildcardSel{fl, tempExprp, tempRefp};
            } else if (VN_IS(tempDTypep, QueueDType)) {
                tempElementp = new AstQueueSel{fl, tempExprp, tempRefp};
            }
            tempDTypep = tempDTypep->virtRefDTypep();
        }

        // Iterating only reads the array, the elements are written through tempElementp
        AstNodeExpr* const arrayp = exprp->cloneTree(false);
        arrayp->foreach([](AstVarRef* refp) { refp->access(VAccess::READ); });
        AstForeachHeader* const headerp = new AstForeachHeader{fl, arrayp, randLoopIndxp};
        AstNodeStmt* const bodyp = newBodyp(tempElementp);
        // TODO: we should just not clone in 'newRandStmtsp' if not necessary
        if (!tempElementp->backp()) VL_DO_DANGLING(pushDeletep(tempElementp), tempElementp);
        return new AstForeach{fl, headerp, bodyp};
    }
    AstNodeStmt* newRandStmtsp(FileLine* fl, AstNodeExpr* exprp, AstVar* randcVarp,
                               AstVar* const outputVarp, int offset = 0,
                               AstMemberDType* memberp = nullptr) {
        AstNodeDType* const memberDtp
            = memberp ? memberp->subDTypep()->skipRefp() : exprp->dtypep()->skipRefp();
        if (const auto* const structDtp = VN_CAST(memberDtp, StructDType)) {
            AstNodeStmt* stmtsp = nullptr;
            if (structDtp->packed()) offset += memberp ? memberp->lsb() : 0;
            for (AstMemberDType* const smemberp : structDtp->memberspList()) {
                AstNodeStmt* randp = nullptr;
                if (structDtp->packed()) {
                    randp = newRandStmtsp(fl, stmtsp ? exprp->cloneTree(false) : exprp, nullptr,
                                          outputVarp, offset, smemberp);
                } else if (smemberp->rand().isRandomizable()) {
                    // IEEE 1800-2023 18.4: an unpacked struct member is only
                    // randomized if its own declaration carries rand/randc.
                    AstStructSel* structSelp
                        = new AstStructSel{fl, exprp->cloneTree(false), smemberp};
                    randp = newRandStmtsp(fl, structSelp, nullptr, outputVarp);
                }
                stmtsp = AstNode::addNextNull(stmtsp, randp);
            }
            return stmtsp;
        } else if (const auto* const unionDtp = VN_CAST(memberDtp, UnionDType)) {
            // Illegal for rand/randc, rejected by type upstream for every such
            // case; nothing valid to build a randomize statement for here.
            if (!unionDtp->packed()) return nullptr;
            AstMemberDType* const firstMemberp = unionDtp->membersp();
            return newRandStmtsp(fl, exprp, nullptr, outputVarp, offset, firstMemberp);
        } else if (const AstClassRefDType* const classRefDtp = VN_CAST(memberDtp, ClassRefDType)) {
            AstFunc* const memberFuncp
                = V3Randomize::newRandomizeFunc(m_memberMap, classRefDtp->classp());
            AstMethodCall* const callp = new AstMethodCall{fl, exprp, "randomize"};
            callp->taskp(memberFuncp);
            callp->dtypeFrom(memberFuncp);
            AstAssign* const assignp = new AstAssign{
                fl, new AstVarRef{fl, outputVarp, VAccess::WRITE},
                new AstAnd{fl, new AstVarRef{fl, outputVarp, VAccess::READ}, callp}};
            return new AstIf{
                fl, new AstNeq{fl, exprp->cloneTree(false), new AstConst{fl, AstConst::Null{}}},
                assignp};
        } else if (AstDynArrayDType* const dynarrayDtp = VN_CAST(memberDtp, DynArrayDType)) {
            return createArrayForeachLoop(fl, dynarrayDtp, exprp, outputVarp);
        } else if (AstQueueDType* const queueDtp = VN_CAST(memberDtp, QueueDType)) {
            return createArrayForeachLoop(fl, queueDtp, exprp, outputVarp);
        } else if (AstUnpackArrayDType* const unpackarrayDtp
                   = VN_CAST(memberDtp, UnpackArrayDType)) {
            return createArrayForeachLoop(fl, unpackarrayDtp, exprp, outputVarp);
        } else if (AstAssocArrayDType* const assocarrayDtp = VN_CAST(memberDtp, AssocArrayDType)) {
            return createArrayForeachLoop(fl, assocarrayDtp, exprp, outputVarp);
        } else if (AstWildcardArrayDType* const wildDtp = VN_CAST(memberDtp, WildcardArrayDType)) {
            return createArrayForeachLoop(fl, wildDtp, exprp, outputVarp);
        } else {
            AstNodeExpr* valp;
            AstNodeDType* const dtypep = memberp ? memberp->subDTypep() : exprp->dtypep();
            if (AstEnumDType* const enumDtp = VN_CAST(dtypep->skipRefToEnump(true), EnumDType)) {
                AstVarRef* const tabRefp = enumValueTabRefp(enumDtp);
                AstNodeExpr* const randp
                    = newRandValue(fl, randcVarp, exprp->findBasicDType(VBasicDTypeKwd::UINT32));
                AstNodeExpr* const moddivp = new AstModDiv{
                    fl, randp, new AstConst{fl, static_cast<uint32_t>(enumDtp->itemCount())}};
                moddivp->dtypep(enumDtp);
                valp = new AstArraySel{fl, tabRefp, moddivp};
            } else {
                valp
                    = newRandValue(fl, randcVarp, (memberp ? memberp->dtypep() : exprp->dtypep()));
            }
            AstAssign* assignp
                = new AstAssign{fl,
                                new AstSel{fl, exprp, offset + (memberp ? memberp->lsb() : 0),
                                           memberp ? memberp->width() : exprp->width()},
                                valp};
            AstVar* varp = nullptr;
            exprp->exists([&](const AstVarRef* varrefp) {
                if (varrefp->access().isWriteOrRW()) varp = varrefp->varp();
                return varp != nullptr;
            });
            return wrapIfRandMode(VN_AS(m_modp, Class), varp, assignp);
        }
    }
    AstNodeExpr* newRandValue(FileLine* const fl, AstVar* const randcVarp,
                              AstNodeDType* const dtypep) {
        if (randcVarp) {
            AstCExpr* const cexprp = new AstCExpr{fl};
            cexprp->add(new AstVarRef{fl, randcVarp, VAccess::READWRITE});
            cexprp->add(".randomize(__Vm_rng)");
            cexprp->dtypep(dtypep);
            return cexprp;
        }

        return new AstRandRNG{
            fl, dtypep->skipRefp()->isFourstate()
                    ? dtypep->findBitDType(dtypep->width(), dtypep->widthMin(), dtypep->numeric())
                    : dtypep};
    }
    // Find pre_randomize/post_randomize task in class hierarchy (walks extendsp chain)
    AstTask* findPrePostTask(AstClass* classp, const string& name) {
        for (AstClass* cp = classp; cp; cp = cp->extendsp() ? cp->extendsp()->classp() : nullptr) {
            if (AstTask* const taskp = VN_CAST(m_memberMap.findMember(cp, name), Task)) {
                return taskp;
            }
        }
        return nullptr;
    }
    AstNodeStmt* newPrePostCall(AstClass* const classp, const string& name) {
        if (AstTask* const userFuncp = findPrePostTask(classp, name)) {
            AstTaskRef* const callp = new AstTaskRef{userFuncp->fileline(), userFuncp};
            return callp->makeStmt();
        }
        return nullptr;
    }
    void addPrePostCall(AstClass* const classp, AstNodeFTask* const funcp, const string& name) {
        funcp->addStmtsp(newPrePostCall(classp, name));
    }
    // Add post_randomize statements, run only when randomize() succeeded
    void addPostRandomizeStmts(AstFunc* const randomizeFuncp, AstNodeStmt* const stmtsp) {
        if (!stmtsp) return;
        FileLine* const fl = stmtsp->fileline();
        randomizeFuncp->addStmtsp(
            new AstIf{fl, new AstVarRef{fl, randomizeFuncp->fvarp(), VAccess::READ}, stmtsp});
    }
    // Per-class virtual wrapper that invokes the class's effective
    // pre_randomize/post_randomize. IEEE 1800-2023 18.6.2: pre_randomize and
    // post_randomize "appear to behave as virtual methods" because randomize()
    // is virtual. The inline `randomize() with` path builds a non-virtual
    // function on the static handle type, so it dispatches pre/post through
    // this wrapper to reach the dynamic type's override.
    AstTask* getCreatePrePostCallback(AstClass* const classp, const string& which) {
        const string name = "__V" + which;
        if (AstTask* const existingp = VN_CAST(m_memberMap.findMember(classp, name), Task)) {
            return existingp;
        }
        AstTask* const taskp = new AstTask{classp->fileline(), name};
        taskp->classMethod(true);
        taskp->isVirtual(classp->isExtended());
        classp->addMembersp(taskp);
        m_memberMap.insert(classp, taskp);
        addPrePostCall(classp, taskp, which);
        return taskp;
    }
    // Build the virtual pre/post wrappers across classp's whole hierarchy so a
    // `randomize() with` through a base handle dispatches to a derived
    // override. Returns whether a pre/post wrapper exists anywhere in the
    // hierarchy (cached per static handle type).
    std::pair<bool, bool> buildPrePostVirtualWrappers(AstClass* const classp) {
        const auto cachedIt = m_prePostWrap.find(classp);
        if (cachedIt != m_prePostWrap.end()) return cachedIt->second;
        std::vector<AstClass*> hierp{classp};
        v3Global.rootp()->foreach([&](AstClass* subp) {
            if (subp != classp && AstClass::isClassExtendedFrom(subp, classp))
                hierp.push_back(subp);
        });
        bool hasPre = false;
        bool hasPost = false;
        for (AstClass* const cp : hierp) {
            if (findPrePostTask(cp, "pre_randomize")) {
                getCreatePrePostCallback(cp, "pre_randomize");
                hasPre = true;
            }
            if (findPrePostTask(cp, "post_randomize")) {
                getCreatePrePostCallback(cp, "post_randomize");
                hasPost = true;
            }
        }
        // Ensure the static handle type owns the slot whenever a subclass
        // overrides, so the virtual call resolves on a base handle.
        if (hasPre) getCreatePrePostCallback(classp, "pre_randomize");
        if (hasPost) getCreatePrePostCallback(classp, "post_randomize");
        const std::pair<bool, bool> result{hasPre, hasPost};
        m_prePostWrap.emplace(classp, result);
        return result;
    }
    AstNodeStmt* newVirtualPrePostCall(AstClass* const classp, const string& which) {
        FileLine* const fl = classp->fileline();
        AstTask* const wrapperp = getCreatePrePostCallback(classp, which);
        AstClassRefDType* const refDTypep = new AstClassRefDType{fl, classp, nullptr};
        v3Global.rootp()->typeTablep()->addTypesp(refDTypep);
        AstMethodCall* const callp
            = new AstMethodCall{fl, new AstThisRef{fl, refDTypep}, wrapperp->name(), nullptr};
        callp->taskp(wrapperp);
        callp->dtypeSetVoid();
        return callp->makeStmt();
    }
    void addVirtualPrePostCall(AstFunc* const randomizeFuncp, AstClass* const classp,
                               const string& which) {
        randomizeFuncp->addStmtsp(newVirtualPrePostCall(classp, which));
    }
    // Check if a class (including inherited members) has any rand class-type members
    bool classHasRandClassMembers(AstClass* classp) {
        return classp->existsMember([](const AstClass*, const AstVar* varp) {
            if (!varp->rand().isRandomizable()) return false;
            const AstNodeDType* const dtypep = varp->dtypep()->skipRefp();
            return VN_IS(dtypep, ClassRefDType);
        });
    }
    // True if this class owns a global constraint: a member-select chain rooted
    // at a rand class-typed handle reaching into a sub-object, or a random static
    // member of another class (V3Width turns a member select of a static into a VarRef).
    bool classOwnsGlobalConstraint(const AstClass* classp) const {
        return classp->existsMember([&](const AstClass*, const AstConstraint* constrp) {
            bool owns = false;
            constrp->foreach([&](const AstNodeExpr* exprp) {
                if (const AstVarRef* const refp = VN_CAST(exprp, VarRef)) {
                    if (refp->user1() && foreignStaticClassp(classp, refp->varp())) owns = true;
                } else if (const AstMemberRef* const memberRefp = VN_CAST(exprp, MemberRef)) {
                    const AstNode* const rootp
                        = const_cast<AstMemberRef*>(memberRefp)->baseFromp(true);
                    // Owns a sub-object constraint if the root is a class handle, or
                    // an array/assoc/queue/unpacked array of class handles.
                    const AstVarRef* const refp = VN_CAST(rootp, VarRef);
                    if (refp && handleClassp(refp->varp())) owns = true;
                }
            });
            return owns;
        });
    }
    // Get or create __VrandCb_pre/__VrandCb_post task for nested callbacks
    AstTask* getCreateNestedCallbackTask(AstClass* classp, const string& suffix) {
        const string name = "__VrandCb_" + suffix;
        AstTask* taskp = VN_CAST(m_memberMap.findMember(classp, name), Task);
        if (taskp) return taskp;
        taskp = new AstTask{classp->fileline(), name};
        taskp->classMethod(true);
        classp->addMembersp(taskp);
        m_memberMap.insert(classp, taskp);
        return taskp;
    }
    // Populate nested callback task body: calls pre/post_randomize on nested rand class members
    void populateNestedCallbackTask(AstTask* const callbackTaskp, AstClass* const classp,
                                    const string& cbName) {
        FileLine* const fl = classp->fileline();
        classp->foreachMember([&](AstClass* ownerClassp, AstVar* memberVarp) {
            if (!memberVarp->rand().isRandomizable()) return;
            const AstNodeDType* const dtypep = memberVarp->dtypep()->skipRefp();
            const AstClassRefDType* const classRefp = VN_CAST(dtypep, ClassRefDType);
            if (!classRefp) return;
            AstClass* const memberClassp = classRefp->classp();
            if (memberClassp == classp) return;  // Avoid self-reference

            // Force-visit member class if not yet processed
            if (memberClassp->user1()) {
                iterate(memberClassp);
                m_solverp->startClass(classp);
            }

            AstNodeStmt* stmtsp = nullptr;

            // 1. Call member.pre/post_randomize() if exists in hierarchy
            if (AstTask* const userFuncp = findPrePostTask(memberClassp, cbName)) {
                AstMethodCall* const callp = new AstMethodCall{
                    fl, new AstVarRef{fl, ownerClassp, memberVarp, VAccess::WRITE}, cbName};
                callp->taskp(userFuncp);
                callp->dtypeSetVoid();
                stmtsp = AstNode::addNext(stmtsp, callp->makeStmt());
            }

            // 2. Call member.__VrandCb_pre/post() for deeper recursion
            if (classHasRandClassMembers(memberClassp)) {
                const string suffix = (cbName == "pre_randomize") ? "pre" : "post";
                AstTask* const nestedTaskp = getCreateNestedCallbackTask(memberClassp, suffix);
                // A cycle of rand class handles makes the callbacks recursive
                if (m_activeClasses.count(memberClassp)) nestedTaskp->recursive(true);
                AstMethodCall* const recurseCallp = new AstMethodCall{
                    fl, new AstVarRef{fl, ownerClassp, memberVarp, VAccess::WRITE},
                    nestedTaskp->name()};
                recurseCallp->taskp(nestedTaskp);
                recurseCallp->dtypeSetVoid();
                stmtsp = AstNode::addNext(stmtsp, recurseCallp->makeStmt());
            }

            if (!stmtsp) return;

            // Wrap in null check
            AstIf* const nullCheckp = new AstIf{
                fl,
                new AstNeq{fl, new AstVarRef{fl, ownerClassp, memberVarp, VAccess::READ},
                           new AstConst{fl, AstConst::Null{}}},
                stmtsp};

            // Wrap in rand_mode check
            callbackTaskp->addStmtsp(wrapIfRandMode(classp, memberVarp, nullCheckp));
        });
    }
    AstVar* getVarFromRef(AstNodeExpr* const exprp) {
        if (AstMemberRef* const memberRefp = VN_CAST(exprp, MemberRef)) {
            return memberRefp->varp();
        } else if (AstVarRef* const varrefp = VN_CAST(exprp, VarRef)) {
            return varrefp->varp();
        }
        exprp->v3fatalSrc("Not a MemberRef nor VarRef");
        return nullptr;  // LCOV_EXCL_LINE
    }
    // Build a reference to a rand_mode/constraint_mode dyn-array.
    // Static-mode vars live on the class package; V3Scope resolves the VarRef later.
    AstNodeExpr* makeModeVarRef(AstNodeExpr* const exprp, AstVar* const modeVarp,
                                const VAccess access) {
        if (modeVarp->lifetime().isStatic()) {
            return new AstVarRef{exprp->fileline(), VN_AS(modeVarp->user2p(), NodeModule),
                                 modeVarp, access};
        }
        if (AstMemberRef* const memberRefp = VN_CAST(exprp, MemberRef)) {
            AstMemberRef* const newMemberRefp = new AstMemberRef{
                exprp->fileline(), memberRefp->fromp()->cloneTree(false), modeVarp};
            newMemberRefp->access(access);
            // The handle leading to the mode array is only read
            newMemberRefp->foreach([](AstVarRef* varrefp) { varrefp->access(VAccess::READ); });
            return newMemberRefp;
        }
        UASSERT_OBJ(VN_IS(exprp, VarRef), exprp, "Should be a VarRef");
        return new AstVarRef{exprp->fileline(), VN_AS(modeVarp->user2p(), Class), modeVarp,
                             access};
    }
    AstNodeExpr* getFromp(AstNodeExpr* const exprp) {
        if (AstMemberRef* const memberRefp = VN_CAST(exprp, MemberRef)) {
            return memberRefp->fromp();
        } else if (AstMethodCall* const methodCallp = VN_CAST(exprp, MethodCall)) {
            return methodCallp->fromp();
        }
        return nullptr;
    }
    AstVar* makeTmpRandModeVar(AstNodeExpr* siblingExprp, AstVar* randModeVarp,
                               AstNode*& storeStmtspr, AstNodeStmt*& restoreStmtspr) {
        FileLine* const fl = randModeVarp->fileline();
        AstVar* const randModeTmpVarp = new AstVar{
            fl, VVarType::BLOCKTEMP, m_modeUniqueNames.get(randModeVarp), randModeVarp->dtypep()};
        randModeTmpVarp->funcLocal(m_ftaskp);
        randModeTmpVarp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
        storeStmtspr = AstNode::addNext(
            storeStmtspr,
            new AstAssign{fl, new AstVarRef{fl, randModeTmpVarp, VAccess::WRITE},
                          makeModeVarRef(siblingExprp, randModeVarp, VAccess::READ)});
        storeStmtspr = AstNode::addNext(
            storeStmtspr,
            makeModeSetLoop(fl, makeModeVarRef(siblingExprp, randModeVarp, VAccess::WRITE),
                            new AstConst{fl, 0}, m_ftaskp));
        restoreStmtspr = AstNode::addNext(
            restoreStmtspr,
            new AstAssign{fl, makeModeVarRef(siblingExprp, randModeVarp, VAccess::WRITE),
                          new AstVarRef{fl, randModeTmpVarp, VAccess::READ}});
        return randModeTmpVarp;
    }
    // Returns the common prefix of two hierarchical accesses, or nullptr if there is none
    // e.g. a.b.c and a.b.d -> a.b
    AstNodeExpr* sliceToCommonPrefix(AstNodeExpr* thisp, AstNodeExpr* otherp) {
        static std::vector<AstNodeExpr*> thisHier, otherHier;  // Keep around
                                                               // to avoid reallocations
        thisHier.clear();
        otherHier.clear();
        while (thisp) {
            thisHier.push_back(thisp);
            thisp = getFromp(thisp);
        }
        while (otherp) {
            otherHier.push_back(otherp);
            otherp = getFromp(otherp);
        }
        AstNodeExpr* commonp = nullptr;
        for (auto thisIt = thisHier.rbegin(), otherIt = otherHier.rbegin();
             thisIt != thisHier.rend() && otherIt != otherHier.rend(); ++thisIt, ++otherIt) {
            if ((*thisIt)->type() != (*otherIt)->type()) break;
            if (AstMemberRef* const memberRefp = VN_CAST(*thisIt, MemberRef)) {
                AstMemberRef* const otherMemberRefp = VN_AS(*otherIt, MemberRef);
                if (memberRefp->varp() == otherMemberRefp->varp()) {
                    commonp = memberRefp;
                    continue;
                }
            } else if (AstMethodCall* const thisMethodCallp = VN_CAST(*thisIt, MethodCall)) {
                AstMethodCall* const otherMethodCallp = VN_AS(*otherIt, MethodCall);
                if (thisMethodCallp->taskp() == otherMethodCallp->taskp()) {
                    commonp = thisMethodCallp;
                    continue;
                }
            } else if (AstVarRef* const firstVarRefp = VN_CAST(*thisIt, VarRef)) {
                AstVarRef* const secondVarRefp = VN_AS(*otherIt, VarRef);
                if (firstVarRefp->varp() == secondVarRefp->varp()) {
                    commonp = firstVarRefp;
                    continue;
                }
            }
            break;
        }
        return commonp;
    }
    void addBasicRandomizeBody(AstFunc* const basicRandomizep, AstClass* const nodep,
                               AstVar* randModeVarp) {
        UINFO(9, "addBasicRTB " << nodep);
        FileLine* const fl = nodep->fileline();
        AstVar* const basicFvarp = basicRandomizep->fvarp();
        AstVarRef* const basicFvarRefp = new AstVarRef{fl, basicFvarp, VAccess::WRITE};
        AstConst* const beginBasicValp = new AstConst{fl, AstConst::WidthedValue{}, 32, 1};
        basicRandomizep->addStmtsp(new AstAssign{fl, basicFvarRefp, beginBasicValp});
        AstNodeFTask* const newp = VN_AS(m_memberMap.findMember(nodep, "new"), NodeFTask);
        UASSERT_OBJ(newp, nodep, "No new() in class");
        nodep->foreachMember([&](AstClass* classp, AstVar* memberVarp) {
            if (!memberVarp->rand().isRandomizable()) return;
            const RandomizeMode randMode = {.asUQuad = memberVarp->user1()};
            if (randMode.usesMode
                && !memberVarp->rand().isRand()) {  // Not randomizable by default
                AstDynArraySel* const setp = new AstDynArraySel{
                    nodep->fileline(),
                    new AstVarRef{fl, VN_AS(randModeVarp->user2p(), NodeModule), randModeVarp,
                                  VAccess::WRITE},
                    new AstConst{nodep->fileline(), randMode.index}};
                setp->dtypeSetUInt32();
                newp->addStmtsp(new AstAssign{fl, setp, new AstConst{fl, 0}});
            }
            if (memberVarp->user3()) return;  // Handled in constraints
            const AstNodeDType* const dtypep = memberVarp->dtypep()->skipRefp();
            if (const AstClassRefDType* const classRefp = VN_CAST(dtypep, ClassRefDType)) {
                if (classRefp->classp() == nodep) {
                    memberVarp->v3warn(E_UNSUPPORTED,
                                       "Unsupported: random member variable with the "
                                       "type of the containing class");
                    return;
                }
                AstFunc* const memberFuncp
                    = memberVarp->globalConstrained()
                          ? V3Randomize::newRandomizeFunc(m_memberMap, classRefp->classp(),
                                                          BASIC_RANDOMIZE_FUNC_NAME)
                          : V3Randomize::newRandomizeFunc(m_memberMap, classRefp->classp());
                // A cycle of rand class handles makes the randomize functions recursive
                if (m_activeClasses.count(classRefp->classp())) memberFuncp->recursive(true);
                AstMethodCall* const callp
                    = memberVarp->globalConstrained()
                          ? new AstMethodCall{fl,
                                              new AstVarRef{fl, classp, memberVarp,
                                                            VAccess::WRITE},
                                              BASIC_RANDOMIZE_FUNC_NAME}
                          : new AstMethodCall{
                                fl, new AstVarRef{fl, classp, memberVarp, VAccess::WRITE},
                                "randomize"};
                callp->taskp(memberFuncp);
                callp->dtypeFrom(memberFuncp);
                AstVarRef* const basicFvarRefReadp = basicFvarRefp->cloneTree(false);
                basicFvarRefReadp->access(VAccess::READ);
                AstIf* const assignIfNotNullp = new AstIf{
                    fl,
                    new AstNeq{fl, new AstVarRef{fl, classp, memberVarp, VAccess::READ},
                               new AstConst{fl, AstConst::Null{}}},
                    new AstAssign{fl, basicFvarRefp->cloneTree(false),
                                  new AstAnd{fl, basicFvarRefReadp, callp}}};
                basicRandomizep->addStmtsp(wrapIfRandMode(nodep, memberVarp, assignIfNotNullp));
            } else {
                AstVar* const randcVarp = randcStatep(memberVarp, nodep);
                AstVarRef* const refp
                    = new AstVarRef{memberVarp->fileline(), classp, memberVarp, VAccess::WRITE};
                AstNodeStmt* const stmtp = newRandStmtsp(fl, refp, randcVarp, basicFvarp);
                if (!refp->backp()) VL_DO_DANGLING(refp->deleteTree(), refp);
                basicRandomizep->addStmtsp(
                    new AstBegin{fl, m_uniqueNames.get("__VrandBlock"), stmtp, false});
            }
        });
    }
    const std::vector<AstClass*>& subclasses(const AstClass* const classp) {
        if (!m_subclassesFilled) {
            m_subclassesFilled = true;
            v3Global.rootp()->foreach([&](AstClass* const subp) {
                for (const AstClassExtends* ep = subp->extendsp(); ep;
                     ep = ep->classp()->extendsp()) {
                    m_subclasses[ep->classp()].push_back(subp);
                }
            });
        }
        return m_subclasses[classp];
    }
    AstVar* newSaveTempp(AstFunc* const funcp, const string& prefix, AstNodeDType* const dtypep) {
        AstVar* const tempp = new AstVar{funcp->fileline(), VVarType::BLOCKTEMP,
                                         m_uniqueNames.get(prefix), dtypep};
        tempp->funcLocal(true);
        tempp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
        funcp->addDeclsp(tempp);
        return tempp;
    }
    // True if randomize() can change an object reachable from a value of type dtypep: a class
    // handle, also in an unpacked array or in a rand member of an unpacked struct
    static bool reachesRandObjects(const AstNodeDType* dtypep) {
        dtypep = dtypep->skipRefp();
        if (VN_IS(dtypep, ClassRefDType)) return true;
        if (dtypep->isNonPackedArray()) return reachesRandObjects(dtypep->virtRefDTypep());
        if (const AstStructDType* const structp = VN_CAST(dtypep, StructDType)) {
            if (structp->packed()) return false;
            for (const AstMemberDType* const memberp : structp->memberspList()) {
                if (memberp->rand().isRandomizable() && reachesRandObjects(memberp->subDTypep())) {
                    return true;
                }
            }
        }
        return false;
    }
    static bool classReachesRandObjects(const AstClass* const classp) {
        return classp->existsMember([](const AstClass*, const AstVar* const varp) {
            return varp->rand().isRandomizable() && reachesRandObjects(varp->dtypep());
        });
    }
    // Return a statement saving into a temporary of funcp the value that newRefp refers to, of
    // type dtypep, and add its restore to restoresp. In a loop, the values go through a queue.
    AstNodeStmt* newSaveValuep(AstFunc* const funcp, AstNodeDType* const dtypep,
                               const std::function<AstNodeExpr*(VAccess)>& newRefp,
                               const bool inLoop, AstNodeStmt*& restoresp) {
        FileLine* const fl = funcp->fileline();
        if (!inLoop) {
            AstVar* const prevVarp = newSaveTempp(funcp, "__Vprev", dtypep);
            restoresp = AstNode::addNextNull(
                restoresp, new AstAssign{fl, newRefp(VAccess::WRITE),
                                         new AstVarRef{fl, prevVarp, VAccess::READ}});
            return new AstAssign{fl, new AstVarRef{fl, prevVarp, VAccess::WRITE},
                                 newRefp(VAccess::READ)};
        }
        AstQueueDType* const queueDTypep = new AstQueueDType{fl, dtypep, nullptr};
        v3Global.rootp()->typeTablep()->addTypesp(queueDTypep);
        AstVar* const queuep = newSaveTempp(funcp, "__Vprev", queueDTypep);
        AstCMethodHard* const pushp
            = new AstCMethodHard{fl, new AstVarRef{fl, queuep, VAccess::WRITE},
                                 VCMethod::ARRAY_PUSH_BACK, newRefp(VAccess::READ)};
        pushp->dtypeSetVoid();
        // Read the front, then drop it: V3Slice would clone a pop_front() for each element of
        // an unpacked array
        AstQueueSel* const frontp
            = new AstQueueSel{fl, new AstVarRef{fl, queuep, VAccess::READ}, new AstConst{fl, 0}};
        AstCMethodHard* const popp = new AstCMethodHard{
            fl, new AstVarRef{fl, queuep, VAccess::READWRITE}, VCMethod::ARRAY_POP_FRONT};
        popp->dtypeSetVoid();
        restoresp
            = AstNode::addNextNull(restoresp, new AstAssign{fl, newRefp(VAccess::WRITE), frontp});
        restoresp = AstNode::addNextNull(restoresp, popp->makeStmt());
        return pushp->makeStmt();
    }
    // Return statements saving into temporaries of funcp the random variables reachable from
    // fromp (nullptr: 'this'), and add their restores to restoresp (IEEE 1800-2023 18.6.3)
    AstNodeStmt* newSaveRandVarsp(AstFunc* const funcp, AstClass* const classp,
                                  AstNodeExpr* const fromp, const bool inLoop,
                                  AstNodeStmt*& restoresp, std::set<const AstClass*>& visitingr,
                                  const AstClass* const onlyDeclClassp = nullptr) {
        // Objects past a cycle of rand class members are not saved
        if (!visitingr.insert(classp).second) return nullptr;
        FileLine* const fl = funcp->fileline();
        AstNodeStmt* savesp = nullptr;
        classp->foreachMember([&](AstClass* const declClassp, AstVar* const varp) {
            if (!varp->rand().isRandomizable()) return;
            // A failed call does not use up a value of the cycle (IEEE 1800-2023 18.4.2). The
            // state belongs to the class whose randomize() uses it, also for an inherited varp.
            // The solver keeps the cycle of a variable that it owns.
            if (varp->isRandC() && !varp->user3()) {
                AstVar* const statep = randcStatep(varp, classp);
                savesp = AstNode::addNextNull(
                    savesp, newSaveValuep(
                                funcp, statep->dtypep(),
                                [&](const VAccess access) -> AstNodeExpr* {
                                    if (!fromp) return new AstVarRef{fl, classp, statep, access};
                                    AstMemberRef* const selp
                                        = new AstMemberRef{fl, fromp->cloneTree(false), statep};
                                    V3LinkLValue::linkLValueSet(selp, access);
                                    return selp;
                                },
                                inLoop, restoresp));
            }
            if (onlyDeclClassp && declClassp != onlyDeclClassp) return;
            const auto newRefp = [&](const VAccess access) -> AstNodeExpr* {
                // A static member belongs to its class, not to the object fromp refers to
                if (!fromp || varp->lifetime().isStatic()) {
                    return new AstVarRef{fl, declClassp, varp, access};
                }
                AstMemberRef* const selp = new AstMemberRef{fl, fromp->cloneTree(false), varp};
                V3LinkLValue::linkLValueSet(selp, access);
                return selp;
            };
            AstNodeDType* const dtypep = varp->dtypep()->skipRefp();
            if (VN_IS(dtypep, ClassRefDType)) {
                // __VBasicRand changes the object, and a nested post_randomize() the handle
                savesp = AstNode::addNextNull(
                    savesp, newSaveRandObjectsp(funcp, varp->dtypep(), newRefp, inLoop, restoresp,
                                                visitingr, true));
                return;
            }
            savesp = AstNode::addNextNull(
                savesp, newSaveValuep(funcp, varp->dtypep(), newRefp, inLoop, restoresp));
            // __VBasicRand also changes the objects in rand arrays and unpacked structs. Their
            // restores run after the value is restored, so they reach the same objects.
            if (reachesRandObjects(dtypep)) {
                savesp = AstNode::addNextNull(
                    savesp, newSaveRandObjectsp(funcp, varp->dtypep(), newRefp, inLoop, restoresp,
                                                visitingr, false));
            }
        });
        visitingr.erase(classp);
        return savesp;
    }
    // Return statements saving the random variables of the objects reachable from the value
    // newExprp refers to, of type dtypep, and add their restores to restoresp. If
    // restoreHandle, the value is a handle that no other restore puts back: copy it, and
    // restore it and the object it referred to.
    AstNodeStmt* newSaveRandObjectsp(AstFunc* const funcp, AstNodeDType* const dtypep,
                                     const std::function<AstNodeExpr*(VAccess)>& newExprp,
                                     const bool inLoop, AstNodeStmt*& restoresp,
                                     std::set<const AstClass*>& visitingr,
                                     const bool restoreHandle) {
        FileLine* const fl = funcp->fileline();
        AstNodeDType* const skipDTypep = dtypep->skipRefp();
        if (const AstClassRefDType* const classRefp = VN_CAST(skipDTypep, ClassRefDType)) {
            AstVar* const objVarp
                = restoreHandle ? newSaveTempp(funcp, "__Vobj", dtypep) : nullptr;
            const auto newObjRefp = [&]() -> AstNodeExpr* {
                if (objVarp) return new AstVarRef{fl, objVarp, VAccess::READ};
                return newExprp(VAccess::READ);
            };
            AstNodeExpr* const objp = newObjRefp();
            AstNodeStmt* objRestoresp = nullptr;
            AstNodeStmt* objSavesp = newSaveRandVarsp(funcp, classRefp->classp(), objp, inLoop,
                                                      objRestoresp, visitingr);
            objSavesp = AstNode::addNextNull(
                objSavesp, newSaveSubclassRandVarsp(funcp, classRefp->classp(), objp, inLoop,
                                                    objRestoresp, visitingr));
            VL_DO_DANGLING(objp->deleteTree(), objp);
            if (!objVarp && !objSavesp) return nullptr;
            AstNodeStmt* savesp = nullptr;
            AstNodeStmt* handleRestoresp = nullptr;
            if (objVarp) {
                savesp = new AstAssign{fl, new AstVarRef{fl, objVarp, VAccess::WRITE},
                                       newExprp(VAccess::READ)};
                if (inLoop) {
                    AstQueueDType* const queueDTypep = new AstQueueDType{fl, dtypep, nullptr};
                    v3Global.rootp()->typeTablep()->addTypesp(queueDTypep);
                    AstVar* const queuep = newSaveTempp(funcp, "__Vobjs", queueDTypep);
                    AstCMethodHard* const pushp = new AstCMethodHard{
                        fl, new AstVarRef{fl, queuep, VAccess::WRITE}, VCMethod::ARRAY_PUSH_BACK,
                        new AstVarRef{fl, objVarp, VAccess::READ}};
                    pushp->dtypeSetVoid();
                    AstCMethodHard* const popp
                        = new AstCMethodHard{fl, new AstVarRef{fl, queuep, VAccess::READWRITE},
                                             VCMethod::ARRAY_POP_FRONT};
                    popp->dtypeSetVoid();
                    savesp->addNext(pushp->makeStmt());
                    handleRestoresp = new AstAssign{
                        fl, new AstVarRef{fl, objVarp, VAccess::WRITE},
                        new AstQueueSel{fl, new AstVarRef{fl, queuep, VAccess::READ},
                                        new AstConst{fl, 0}}};
                    handleRestoresp->addNext(popp->makeStmt());
                }
                handleRestoresp = AstNode::addNextNull(
                    handleRestoresp, new AstAssign{fl, newExprp(VAccess::WRITE),
                                                   new AstVarRef{fl, objVarp, VAccess::READ}});
            }
            if (objSavesp) {
                const auto newIfNotNullp = [&](AstNodeStmt* const stmtsp) {
                    return new AstIf{
                        fl, new AstNeq{fl, newObjRefp(), new AstConst{fl, AstConst::Null{}}},
                        stmtsp};
                };
                savesp = AstNode::addNextNull(savesp, newIfNotNullp(objSavesp));
                handleRestoresp
                    = AstNode::addNextNull(handleRestoresp, newIfNotNullp(objRestoresp));
            }
            restoresp = AstNode::addNextNull(restoresp, handleRestoresp);
            return savesp;
        }
        if (skipDTypep->isNonPackedArray()) {
            // The restore loop runs after the array is restored, so it visits the same elements
            AstNodeDType* elemDTypep = skipDTypep;
            while (elemDTypep->skipRefp()->isNonPackedArray()) {
                elemDTypep = elemDTypep->skipRefp()->virtRefDTypep();
            }
            AstVar* const elemVarp = newSaveTempp(funcp, "__Velem", elemDTypep);
            AstNodeStmt* elemRestoresp = nullptr;
            AstNodeStmt* const elemSavesp = newSaveRandObjectsp(
                funcp, elemDTypep,
                [&](const VAccess access) { return new AstVarRef{fl, elemVarp, access}; }, true,
                elemRestoresp, visitingr, false);
            if (!elemSavesp) {
                VL_DO_DANGLING(pushDeletep(elemVarp->unlinkFrBack()), elemVarp);
                return nullptr;
            }
            const auto newLoopp = [&](AstNodeStmt* const stmtsp) {
                return newArrayForeachp(
                    fl, skipDTypep, newExprp(VAccess::READ), [&](AstNodeExpr* const elemp) {
                        AstNodeStmt* const bodyp = new AstAssign{
                            fl, new AstVarRef{fl, elemVarp, VAccess::WRITE}, elemp};
                        return AstNode::addNext(bodyp, stmtsp);
                    });
            };
            restoresp = AstNode::addNextNull(restoresp, newLoopp(elemRestoresp));
            return newLoopp(elemSavesp);
        }
        // reachesRandObjects() leaves only an unpacked struct here
        const AstStructDType* const structp = VN_AS(skipDTypep, StructDType);
        AstNodeStmt* savesp = nullptr;
        for (AstMemberDType* const memberp : structp->memberspList()) {
            // IEEE 1800-2023 18.4: only rand members of an unpacked struct are randomized
            if (!memberp->rand().isRandomizable() || !reachesRandObjects(memberp->subDTypep())) {
                continue;
            }
            savesp = AstNode::addNextNull(savesp, newSaveRandObjectsp(
                                                      funcp, memberp->subDTypep(),
                                                      [&](const VAccess access) -> AstNodeExpr* {
                                                          return new AstStructSel{
                                                              fl, newExprp(access), memberp};
                                                      },
                                                      inLoop, restoresp, visitingr, false));
        }
        return savesp;
    }
    // As newSaveRandVarsp, for the random variables that a subclass of classp declares, when
    // objp refers to an object of that subclass
    AstNodeStmt* newSaveSubclassRandVarsp(AstFunc* const funcp, AstClass* const classp,
                                          AstNodeExpr* const objp, const bool inLoop,
                                          AstNodeStmt*& restoresp,
                                          std::set<const AstClass*>& visitingr) {
        FileLine* const fl = funcp->fileline();
        AstNodeStmt* savesp = nullptr;
        for (AstClass* const subp : subclasses(classp)) {
            AstClassRefDType* const refDTypep = new AstClassRefDType{fl, subp, nullptr};
            v3Global.rootp()->typeTablep()->addTypesp(refDTypep);
            AstVar* const castVarp = newSaveTempp(funcp, "__Vsubclass", refDTypep);
            AstVarRef* const castRefp = new AstVarRef{fl, castVarp, VAccess::READ};
            AstNodeStmt* subRestoresp = nullptr;
            AstNodeStmt* const subSavesp
                = newSaveRandVarsp(funcp, subp, castRefp, inLoop, subRestoresp, visitingr, subp);
            VL_DO_DANGLING(castRefp->deleteTree(), castRefp);
            if (!subSavesp) {
                VL_DO_DANGLING(pushDeletep(castVarp->unlinkFrBack()), castVarp);
                continue;
            }
            const auto newIfCastp = [&](AstNodeStmt* const stmtsp) {
                AstCastDynamic* const castp = new AstCastDynamic{
                    fl, objp->cloneTree(false), new AstVarRef{fl, castVarp, VAccess::WRITE}};
                return new AstIf{
                    fl, new AstNeq{fl, castp, new AstConst{fl, AstConst::WidthedValue{}, 32, 0}},
                    stmtsp};
            };
            savesp = AstNode::addNextNull(savesp, newIfCastp(subSavesp));
            restoresp = AstNode::addNextNull(restoresp, newIfCastp(subRestoresp));
        }
        return savesp;
    }
    // Add to funcp the statements saving the random variables of 'this', of class classp,
    // and return the statements restoring them if randomize() fails
    AstNodeStmt* addSaveRandVars(AstFunc* const funcp, AstClass* const classp) {
        AstNodeStmt* restoresp = nullptr;
        std::set<const AstClass*> visiting;
        AstNodeStmt* savesp = newSaveRandVarsp(funcp, classp, nullptr, false, restoresp, visiting);
        if (!subclasses(classp).empty()) {
            // 'this' can refer to an object of a subclass
            AstClassRefDType* const refDTypep
                = new AstClassRefDType{funcp->fileline(), classp, nullptr};
            v3Global.rootp()->typeTablep()->addTypesp(refDTypep);
            AstThisRef* const thisp = new AstThisRef{funcp->fileline(), refDTypep};
            savesp = AstNode::addNextNull(
                savesp,
                newSaveSubclassRandVarsp(funcp, classp, thisp, false, restoresp, visiting));
            VL_DO_DANGLING(thisp->deleteTree(), thisp);
        }
        if (savesp) funcp->addStmtsp(savesp);
        return restoresp;
    }
    // Add to funcp an if that runs restoresp when randomize() failed
    static void addRestoreIfFailed(AstFunc* const funcp, AstNodeStmt* const restoresp) {
        if (!restoresp) return;
        FileLine* const fl = funcp->fileline();
        AstVar* const fvarp = funcp->fvarp();
        funcp->addStmtsp(
            new AstIf{fl, new AstLogNot{fl, new AstVarRef{fl, fvarp, VAccess::READ}}, restoresp});
    }

    // Creates a lvalue reference to the randomize mode var. Called by visit(AstNodeFTaskRef*)
    AstNodeExpr* makeModeAssignLhs(FileLine* const fl, AstClass* const classp,
                                   AstNodeExpr* const fromp, AstVar* const modeVarp) {
        // For static constraint mode vars, always use VarRef (not MemberRef).
        // At this point V3Class hasn't run yet, so user2p may be nullptr.
        // Generate VarRef with classp as module; V3Scope will update varScopep later
        // when the variable is moved to the class package.
        if (modeVarp->lifetime().isStatic()) {
            // Hint owning class so V3Scope resolves from derived call sites.
            if (fromp) VL_DO_DANGLING(fromp->unlinkFrBack()->deleteTree(), fromp);
            return new AstVarRef{fl, VN_AS(modeVarp->user2p(), NodeModule), modeVarp,
                                 VAccess::WRITE};
        } else if (classp == m_modp) {
            // Called on 'this' or a member of 'this'
            return new AstVarRef{fl, VN_AS(modeVarp->user2p(), NodeModule), modeVarp,
                                 VAccess::WRITE};
        } else {
            AstMemberRef* const memberRefp = new AstMemberRef{fl, fromp->unlinkFrBack(), modeVarp};
            memberRefp->access(VAccess::WRITE);
            return memberRefp;
        }
    }
    // Replace the node with an assignment to the mode variable. Called by visit(AstNodeFTaskRef*)
    void replaceWithModeAssign(AstNodeFTaskRef* const ftaskRefp, AstNode* const receiverp,
                               AstNodeExpr* const lhsp) {
        replaceWithModeAssignAndAppend(ftaskRefp, receiverp, lhsp, nullptr);
    }
    // Append BEFORE swap; backp()/nextp() unreliable after replaceWith.
    void replaceWithModeAssignAndAppend(AstNodeFTaskRef* const ftaskRefp, AstNode* const receiverp,
                                        AstNodeExpr* const lhsp, AstNode* const appendStmtp) {
        FileLine* const fl = ftaskRefp->fileline();
        if (ftaskRefp->argsp()) {
            UASSERT_OBJ(VN_IS(ftaskRefp->backp(), StmtExpr), ftaskRefp, "Should be a statement");
            AstNodeExpr* const rhsp = ftaskRefp->argsp()->exprp()->unlinkFrBack();
            AstNode* newStmtp = nullptr;
            if (receiverp) {
                // Called on a rand member variable/constraint. Set the variable/constraint's
                // mode
                const RandomizeMode rmode = {.asUQuad = receiverp->user1()};
                UASSERT_OBJ(rmode.usesMode, ftaskRefp, "Failed to set usesMode");
                AstDynArraySel* const setp
                    = new AstDynArraySel{fl, lhsp, new AstConst{fl, rmode.index}};
                setp->dtypeSetUInt32();
                newStmtp = new AstAssign{fl, setp, rhsp};
            } else {
                // For rand_mode: Called on 'this' or a non-rand class instance.
                // For constraint_mode: Called on a class instance.
                // Set the rand mode of all members
                newStmtp = makeModeSetLoop(fl, lhsp, rhsp, m_ftaskp);
            }
            if (appendStmtp) newStmtp->addNext(appendStmtp);
            m_stmtp->replaceWith(newStmtp);
            VL_DO_CLEAR(pushDeletep(m_stmtp), m_stmtp = nullptr);
        } else {
            UASSERT_OBJ(receiverp, ftaskRefp, "Should have receiver");
            UASSERT_OBJ(!appendStmtp, ftaskRefp, "Append path requires arg-form rand_mode");
            const RandomizeMode rmode = {.asUQuad = receiverp->user1()};
            UASSERT_OBJ(rmode.usesMode, ftaskRefp, "Failed to set usesMode");
            AstDynArraySel* const setp
                = new AstDynArraySel{fl, lhsp, new AstConst{fl, rmode.index}};
            setp->dtypeSetUInt32();
            ftaskRefp->replaceWith(setp);
            VL_DO_DANGLING(pushDeletep(ftaskRefp), ftaskRefp);
        }
    };

    // Wrap obj.randomize() with null guard: (obj != null) ? obj.randomize() : 0
    // IEEE 1800 requires randomize() on null handle to return 0.
    // Uses user4() to prevent re-wrapping during iterateChildren.
    void wrapRandomizeCallWithNullGuard(AstNodeFTaskRef* nodep) {
        AstMethodCall* const callp = VN_CAST(nodep, MethodCall);
        if (!callp) return;
        if (callp->user4SetOnce()) return;
        FileLine* const fl = callp->fileline();
        AstNodeExpr* const checkp
            = new AstNeq{fl, callp->fromp()->cloneTree(false), new AstConst{fl, AstConst::Null{}}};
        VNRelinker relinker;
        callp->unlinkFrBack(&relinker);
        relinker.relink(new AstCond{fl, checkp, callp, new AstConst{fl, 0}});
    }

    // Handle inline random variable control. After this, the randomize() call has no args
    void handleRandomizeArgs(AstNodeFTaskRef* const nodep) {
        if (!nodep->argsp()) return;
        // Strip the null literal arg. V3Width already rejected mixed/non-null
        // AstConst args.
        bool hasNullArg = false;
        for (AstArg* const argp : nodep->argspList()) {
            if (const AstConst* const constp = VN_CAST(argp->exprp(), Const)) {
                UASSERT_OBJ(constp->num().isNull(), constp,
                            "Non-null AstConst arg to randomize() should have been "
                            "rejected by V3Width");
                hasNullArg = true;
                VL_DO_DANGLING(argp->unlinkFrBack()->deleteTree(), argp);
            }
        }
        // This assumes arguments to always be a member sel from nodep->fromp(), if applicable
        // e.g. LinkDot transformed a.randomize(b, a.c) -> a.randomize(a.b, a.c)
        // Merge pins with common prefixes so that setting their rand mode doesn't interfere
        // with each other.
        // e.g. a.randomize(a.b, a.c, a.b.d) -> a.randomize(a.b, a.c)
        for (AstArg *argp = nodep->argsp(), *nextp = nullptr; argp; argp = nextp) {
            nextp = VN_AS(argp->nextp(), Arg);
            for (AstArg* const otherArgp : VNList<AstArg>{nextp}) {
                if (AstNodeExpr* const prefixp
                    = sliceToCommonPrefix(argp->exprp(), otherArgp->exprp())) {
                    if (prefixp == argp->exprp()) {
                        if (nextp == otherArgp) nextp = VN_AS(nextp->nextp(), Arg);
                        VL_DO_DANGLING(otherArgp->unlinkFrBack()->deleteTree(), otherArgp);
                        continue;
                    }
                }
                if (AstNodeExpr* const prefixp
                    = sliceToCommonPrefix(otherArgp->exprp(), argp->exprp())) {
                    if (prefixp == otherArgp->exprp()) {
                        VL_DO_DANGLING(argp->unlinkFrBack()->deleteTree(), argp);
                        break;
                    }
                }
            }
        }
        // Construct temp vars, and store and restore statements
        std::set<AstVar*> savedRandModeVarps;
        AstVar* tmpVarps = nullptr;
        AstNode* storeStmtsp = nullptr;
        AstNode* setStmtsp = nullptr;
        AstNodeStmt* restoreStmtsp = nullptr;
        for (AstArg* const argp : nodep->argspList()) {
            AstNodeExpr* exprp = argp->exprp();
            AstNodeExpr* const commonPrefixp = sliceToCommonPrefix(exprp, nodep);
            UASSERT_OBJ(commonPrefixp != exprp, nodep,
                        "Common prefix should be different than pin");
            FileLine* const fl = argp->fileline();
            while (exprp) {
                if (commonPrefixp == exprp) break;
                AstVar* const randVarp = getVarFromRef(exprp);
                AstClass* const classp = VN_AS(randVarp->user2p(), Class);
                AstVar* const randModeVarp = randVarp->lifetime().isStatic()
                                                 ? getStaticRandModeVar(classp)
                                                 : RandModeVars::randModeVarp(classp);
                UASSERT_OBJ(randModeVarp, randVarp,
                            "Rand var with rand_mode must have a mode array");
                if (savedRandModeVarps.find(randModeVarp) == savedRandModeVarps.end()) {
                    AstVar* const randModeTmpVarp
                        = makeTmpRandModeVar(exprp, randModeVarp, storeStmtsp, restoreStmtsp);
                    savedRandModeVarps.insert(randModeVarp);
                    tmpVarps = AstNode::addNext(tmpVarps, randModeTmpVarp);
                }
                const RandomizeMode randMode = {.asUQuad = randVarp->user1()};
                AstDynArraySel* const setp
                    = new AstDynArraySel{fl, makeModeVarRef(exprp, randModeVarp, VAccess::WRITE),
                                         new AstConst{fl, randMode.index}};
                setp->dtypeSetUInt32();
                setStmtsp
                    = AstNode::addNext(setStmtsp, new AstAssign{fl, setp, new AstConst{fl, 1}});
                exprp = getFromp(exprp);
            }
            VL_DO_DANGLING(argp->unlinkFrBack()->deleteTree(), argp);
        }
        if (hasNullArg) {  // Re-point to the per-class __Vrandomize_null wrapper
            AstClass* targetClassp = nullptr;
            AstMethodCall* const methodCallp = VN_CAST(nodep, MethodCall);
            if (methodCallp) {
                const AstNodeDType* const fromDTypep = methodCallp->fromp()->dtypep();
                const AstClassRefDType* const crdtp
                    = VN_CAST(fromDTypep->skipRefp(), ClassRefDType);
                UASSERT_OBJ(crdtp, nodep, "randomize(null) receiver is not a class type");
                targetClassp = crdtp->classp();
            } else {
                targetClassp = VN_CAST(m_modp, Class);
            }
            UASSERT_OBJ(targetClassp, nodep, "randomize(null) target class unresolved");
            AstFunc* const checkOnlyFuncp = getCreateRandomizeNullFunc(targetClassp);
            nodep->name(checkOnlyFuncp->name());
            nodep->taskp(checkOnlyFuncp);
            nodep->dtypeFrom(checkOnlyFuncp->dtypep());
        }
        if (tmpVarps) {
            UASSERT_OBJ(storeStmtsp && setStmtsp && restoreStmtsp, nodep, "Should have stmts");
            VNRelinker relinker;
            m_stmtp->unlinkFrBack(&relinker);
            AstNode* const stmtsp = storeStmtsp;
            stmtsp->addNext(setStmtsp);
            stmtsp->addNext(m_stmtp);
            stmtsp->addNext(restoreStmtsp);
            relinker.relink(stmtsp);
            // After relinking, so the function body is complete
            addTempVarsp(tmpVarps);
        }
    }

    // Create a class method `__Vrandomize_null` that implements the IEEE
    // 1800-2023 18.11 semantic: validate all declared constraints against the
    // current runtime values without assigning new ones. Body is:
    //   1. pre_randomize() -- always (IEEE 1800-2023 18.6.2; 18.11 has no
    //      carve-out for the null case).
    //   2. Compute result:
    //      - no constraints: `fvar = 1` (trivially satisfied; IEEE 18.11.1).
    //      - has constraints: clear solver constraints, re-run
    //        `__Vsetup_constraints`, then `fvar = gen.next_check_only(rng)`.
    //   3. if (fvar) post_randomize() -- IEEE 1800-2023 18.6.3 says
    //      post_randomize is not called when randomize() fails.
    AstFunc* getCreateRandomizeNullFunc(AstClass* const classp) {
        static constexpr const char* const name = "__Vrandomize_null";
        if (AstFunc* const existingp = VN_AS(m_memberMap.findMember(classp, name), Func)) {
            return existingp;
        }
        FileLine* const fl = classp->fileline();
        AstFunc* const funcp = V3Randomize::newRandomizeFunc(m_memberMap, classp, name);
        AstVar* const fvarp = funcp->fvarp();

        // 1. pre_randomize -- always
        addPrePostCall(classp, funcp, "pre_randomize");

        // 2. Compute result
        AstNodeExpr* const resultp = m_solverp->lowerCheckOnly(classp, funcp);
        funcp->addStmtsp(new AstAssign{fl, new AstVarRef{fl, fvarp, VAccess::WRITE}, resultp});

        // 3. post_randomize -- only if result is non-zero
        addPostRandomizeStmts(funcp, newPrePostCall(classp, "post_randomize"));

        return funcp;
    }

    // VISITORS
    void visit(AstNodeModule* nodep) override {
        VL_RESTORER(m_modp);
        VL_RESTORER(m_randCaseNum);
        VL_RESTORER_COPY(m_randArrayUniqueNames);
        m_modp = nodep;
        m_randCaseNum = 0;
        m_randArrayUniqueNames.reset();
        iterateChildren(nodep);
    }
    void visit(AstNodeFTask* nodep) override {
        VL_RESTORER(m_ftaskp);
        m_ftaskp = nodep;
        iterateChildren(nodep);
    }
    void visit(AstClass* nodep) override {
        VL_RESTORER(m_modp);
        VL_RESTORER(m_randCaseNum);
        m_modp = nodep;
        m_randCaseNum = 0;
        m_solverp->startClass(nodep);

        iterateChildren(nodep);
        if (!nodep->user1()) return;  // Doesn't need randomize, or already processed
        // Clear now so a cycle of rand class handles does not revisit this class
        nodep->user1(false);
        m_activeClasses.insert(nodep);
        UINFO(9, "Define randomize() for " << nodep);
        nodep->baseMostClassp()->needRNG(true);

        // Detect global-constraint ownership BEFORE the constraint items are
        // unlinked into setup tasks below (after that the member-selects are gone).
        const bool basicFirst = classOwnsGlobalConstraint(nodep);

        FileLine* const fl = nodep->fileline();
        AstFunc* const randomizep = V3Randomize::newRandomizeFunc(m_memberMap, nodep);
        AstVar* const fvarp = randomizep->fvarp();
        AstVar* const randModeVarp = RandModeVars::randModeVarp(nodep);
        addPrePostCall(nodep, randomizep, "pre_randomize");

        // Call nested pre_randomize on rand class-type members (IEEE 18.4.1)
        if (classHasRandClassMembers(nodep)) {
            AstTask* const preTaskp = getCreateNestedCallbackTask(nodep, "pre");
            populateNestedCallbackTask(preTaskp, nodep, "pre_randomize");
            randomizep->addStmtsp((new AstTaskRef{fl, preTaskp})->makeStmt());
        }

        // Base-class constraints are consumed below even if not visited yet; lower size() first
        nodep->foreachMember([&](AstClass* const classp, AstConstraint* const constrp) {
            if (classp == nodep) return;
            VL_RESTORER(m_modp);
            m_modp = classp;
            iterate(constrp);
        });

        // A basicFirst owner basic-randomizes first, then the solver overrides the
        // constrained leaves, so a globally-constrained leaf (not user3) is still
        // basic-randomized when its type is randomized standalone. Save the random
        // variables first, to restore them if randomize() fails. Otherwise __VBasicRand runs
        // after the solve, and can still fail in an object a rand member reaches.
        AstNodeStmt* const restoresp = basicFirst || classReachesRandObjects(nodep)
                                           ? addSaveRandVars(randomizep, nodep)
                                           : nullptr;

        // Both IS_RANDOMIZED and IS_RANDOMIZED_GLOBAL classes need full constraint support
        // IS_RANDOMIZED_GLOBAL classes can be randomized independently
        AstNodeExpr* const beginValp
            = m_solverp->lowerClassRandomize(nodep, randomizep, randModeVarp);

        AstFunc* const basicRandomizep
            = V3Randomize::newRandomizeFunc(m_memberMap, nodep, BASIC_RANDOMIZE_FUNC_NAME);
        addBasicRandomizeBody(basicRandomizep, nodep, randModeVarp);
        AstFuncRef* const basicCallp = new AstFuncRef{fl, basicRandomizep};
        if (basicFirst) {
            randomizep->addStmtsp(
                new AstAssign{fl, new AstVarRef{fl, fvarp, VAccess::WRITE}, basicCallp});
            randomizep->addStmtsp(
                new AstAssign{fl, new AstVarRef{fl, fvarp, VAccess::WRITE},
                              new AstAnd{fl, new AstVarRef{fl, fvarp, VAccess::READ}, beginValp}});
            m_solverp->addAfterClassSolve(nodep, randomizep);
            addRestoreIfFailed(randomizep, restoresp);
        } else {
            randomizep->addStmtsp(
                new AstAssign{fl, new AstVarRef{fl, fvarp, VAccess::WRITE}, beginValp});
            m_solverp->addAfterClassSolve(nodep, randomizep);
            // Fill the variables the solver does not own only if it succeeded (IEEE
            // 1800-2023 18.6.3)
            randomizep->addStmtsp(new AstIf{
                fl, new AstVarRef{fl, fvarp, VAccess::READ},
                new AstAssign{fl, new AstVarRef{fl, fvarp, VAccess::WRITE}, basicCallp}});
            addRestoreIfFailed(randomizep, restoresp);
        }

        // Call nested post_randomize on rand class-type members (IEEE 18.4.1)
        AstNodeStmt* postp = nullptr;
        if (classHasRandClassMembers(nodep)) {
            AstTask* const postTaskp = getCreateNestedCallbackTask(nodep, "post");
            populateNestedCallbackTask(postTaskp, nodep, "post_randomize");
            postp = (new AstTaskRef{fl, postTaskp})->makeStmt();
        }
        postp = AstNode::addNextNull(postp, newPrePostCall(nodep, "post_randomize"));
        addPostRandomizeStmts(randomizep, postp);
        m_activeClasses.erase(nodep);
    }
    void visit(AstRandCase* nodep) override {
        // RANDCASE
        //   CASEITEM expr1 : stmt1
        //   CASEITEM expr2 : stmt2
        // ->
        //   tmp = URandomRange{0, num} + 1   // + 1 so weight 0 means never
        //   if (tmp < expr1) stmt1;
        //   else if (tmp < (expr2 + expr1)) stmt1;
        //   else warning
        // Note this code assumes that the expressions after V3Const are fast to compute
        // Optimize: we would be better with a binary search tree to reduce ifs that execute
        UINFOTREE(9, nodep, "", "rcin:");
        AstNodeDType* const sumDTypep = nodep->findUInt64DType();

        FileLine* const fl = nodep->fileline();
        const std::string name = "__Vrandcase" + cvtToStr(m_randCaseNum++);
        AstVar* const randVarp = new AstVar{fl, VVarType::BLOCKTEMP, name, sumDTypep};
        randVarp->noSubst(true);
        randVarp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
        addTempVarsp(randVarp);
        AstNodeExpr* sump = new AstConst{fl, AstConst::WidthedValue{}, 64, 0};
        AstIf* const firstIfsp
            = new AstIf{fl, new AstConst{fl, AstConst::BitFalse{}}, nullptr, nullptr};
        AstIf* ifsp = firstIfsp;

        for (AstCaseItem* const itemp : nodep->itemspList()) {
            AstNodeExpr* const condp = itemp->condsp()->unlinkFrBack();
            sump
                = new AstAdd{condp->fileline(), sump, new AstExtend{itemp->fileline(), condp, 64}};
            AstNodeStmt* const stmtsp
                = itemp->stmtsp() ? itemp->stmtsp()->unlinkFrBackWithNext() : nullptr;
            AstVarRef* const randVarRefp = new AstVarRef{fl, randVarp, VAccess::WRITE};
            AstIf* const newifp
                = new AstIf{itemp->fileline(),
                            new AstLte{condp->fileline(), randVarRefp, sump->cloneTreePure(true)},
                            stmtsp, nullptr};
            ifsp->addElsesp(newifp);
            ifsp = newifp;
        }
        AstDisplay* const dispp = new AstDisplay{
            fl, VDisplayType::DT_ERROR, "All randcase items had 0 weights (IEEE 1800-2023 18.16)",
            nullptr, nullptr};
        UASSERT_OBJ(m_modp, nodep, "randcase not under module");
        dispp->fmtp()->timeunit(m_modp->timeunit());
        ifsp->addElsesp(dispp);

        AstNodeExpr* const randp = new AstRand{fl, nullptr, false};
        randp->dtypeSetUInt64();
        AstVarRef* const randVarRefp = new AstVarRef{fl, randVarp, VAccess::WRITE};
        AstNode* const newp
            = new AstAssign{fl, randVarRefp,
                            new AstAdd{fl, new AstConst{fl, AstConst::Unsized64{}, 1},
                                       new AstModDiv{fl, randp, sump}}};
        newp->addNext(firstIfsp);
        if (debug() >= 9) newp->dumpTreeAndNext(cout, "-  rcnew: ");
        nodep->replaceWith(newp);
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }
    void visit(AstNodeFTaskRef* nodep) override {
        if (nodep->name() == "rand_mode") {
            AstMethodCall* const methodCallp = VN_CAST(nodep, MethodCall);
            AstNodeExpr* const fromp = methodCallp ? methodCallp->fromp() : nullptr;
            const RandModeTarget randModeTarget = RandModeTarget::get(fromp, m_modp);
            UASSERT_OBJ(randModeTarget.classp, nodep,
                        "Should have checked in RandomizeMarkVisitor");
            AstVar* const receiverp = randModeTarget.receiverp;
            const bool isClassLevel = !(receiverp && receiverp->rand().isRand());
            // Class-level rand_mode(N) must also flush the shared static array.
            AstNode* classLevelStaticLoopp = nullptr;
            if (isClassLevel && nodep->argsp()) {
                if (AstVar* const sVarp = getStaticRandModeVar(randModeTarget.classp)) {
                    FileLine* const fl = nodep->fileline();
                    AstNodeExpr* const staticLhsp
                        = makeModeAssignLhs(fl, randModeTarget.classp, nullptr, sVarp);
                    AstNodeExpr* const argClonep = nodep->argsp()->exprp()->cloneTreePure(false);
                    classLevelStaticLoopp = makeModeSetLoop(fl, staticLhsp, argClonep, m_ftaskp);
                }
            }
            const bool receiverIsStaticRand
                = receiverp && receiverp->rand().isRand() && receiverp->lifetime().isStatic();
            AstVar* const randModeVarp = receiverIsStaticRand
                                             ? getStaticRandModeVar(randModeTarget.classp)
                                             : RandModeVars::randModeVarp(randModeTarget.classp);
            if (!randModeVarp) {
                UASSERT_OBJ(isClassLevel && classLevelStaticLoopp, nodep,
                            "Per-instance rand_mode var missing without static fallback");
                UASSERT_OBJ(VN_IS(nodep->backp(), StmtExpr), nodep, "Should be a statement");
                m_stmtp->replaceWith(classLevelStaticLoopp);
                VL_DO_CLEAR(pushDeletep(m_stmtp), m_stmtp = nullptr);
                return;
            }
            AstNodeExpr* const lhsp = makeModeAssignLhs(nodep->fileline(), randModeTarget.classp,
                                                        randModeTarget.fromp, randModeVarp);
            replaceWithModeAssignAndAppend(
                nodep, receiverp && receiverp->rand().isRand() ? receiverp : nullptr, lhsp,
                classLevelStaticLoopp);
            return;
        }

        if (nodep->name() == "constraint_mode") {
            AstMethodCall* const methodCallp = VN_CAST(nodep, MethodCall);
            AstNodeExpr* fromp = methodCallp ? methodCallp->fromp() : nullptr;
            AstConstraint* constrp = nullptr;
            AstClass* classp = VN_CAST(m_modp, Class);
            if (AstConstraintRef* const constrRefp = VN_CAST(fromp, ConstraintRef)) {
                constrp = constrRefp->constrp();
                if (constrRefp->fromp()) {
                    fromp = constrRefp->fromp();
                    classp = VN_AS(fromp->dtypep()->skipRefp(), ClassRefDType)->classp();
                }
            } else if (fromp) {
                classp = VN_AS(fromp->dtypep()->skipRefp(), ClassRefDType)->classp();
            }
            UASSERT_OBJ(classp, nodep, "Failed to find class");
            // Use correct mode variable based on whether constraint is static
            AstVar* const constraintModeVarp = (constrp && constrp->isStatic())
                                                   ? getStaticConstraintModeVar(classp)
                                                   : getConstraintModeVar(classp);
            AstNodeExpr* const lhsp
                = makeModeAssignLhs(nodep->fileline(), classp, fromp, constraintModeVarp);
            replaceWithModeAssign(nodep, constrp, lhsp);
            return;
        }

        if (nodep->name() != "randomize") {
            // Iterate children so nested rand_mode/constraint_mode/randomize calls
            // inside function arguments are still visited and transformed
            iterateChildren(nodep);
            return;
        }

        if (nodep->classOrPackagep() && nodep->classOrPackagep()->name() == "std") {
            // Handle std::randomize; create wrapper function that calls basicStdRandomization on
            // each varref argument, then transform nodep to call that wrapper
            const bool inStaticContext = m_ftaskp && m_ftaskp->isStatic();
            AstVar* const stdrandp = createStdRandomGenerator(m_modp);
            AstFunc* const randomizeFuncp
                = V3Randomize::newRandomizeStdFunc(m_modp, m_inlineUniqueStdName.get(nodep));
            // When called from a static function, mark helper and stdrand as static
            // so V3Class moves them to __Vclpkg alongside the calling function
            if (inStaticContext) {
                stdrandp->lifetime(VLifetime::STATIC_EXPLICIT);
                randomizeFuncp->isStatic(true);
            }
            randomizeFuncp->addStmtsp(new AstAssign{
                nodep->fileline(),
                new AstVarRef{nodep->fileline(), randomizeFuncp->fvarp(), VAccess::WRITE},
                new AstConst{nodep->fileline(), AstConst::WidthedValue{}, 32, 1}});
            std::unique_ptr<CaptureVisitor> withCapturep;
            int argn = 0;
            AstWith* const withp = nodep->withp();
            // IEEE 1800-2023 18.6.3: "If randomize() fails, the constraints are infeasible, and
            // the random variables retain their previous values." Save every argument before
            // any basic randomization, and restore them if the solver fails.
            AstNodeStmt* restoreStmtsp = nullptr;
            AstNodeStmt* basicStmtsp = nullptr;
            for (const AstArg* const argp : nodep->argspList()) {
                AstNodeExpr* const exprp = argp->exprp();
                AstCMethodHard* const basicMethodp = new AstCMethodHard{
                    nodep->fileline(),
                    new AstVarRef{nodep->fileline(), stdrandp, VAccess::READWRITE},
                    VCMethod::RANDOMIZER_BASIC_STD_RANDOMIZATION};
                AstVar* const refvarp
                    = new AstVar{exprp->fileline(), VVarType::MEMBER,
                                 "__Varg"s + std::to_string(++argn), exprp->dtypep()};
                refvarp->setStdRandomizeArg();
                // Replace argument occurrences in 'with' clause with __Varg* reference.
                if (withp) {
                    withp->foreach([&](AstNodeExpr* exp) {
                        if (isSimilarNode(exp, exprp)) {
                            AstVarRef* const replaceVarp
                                = new AstVarRef{exprp->fileline(), refvarp, VAccess::READ};
                            exp->replaceWith(replaceVarp);
                            replaceVarp->user1(exp->user1());
                            replaceVarp->varp()->user2p(m_modp);
                            VL_DO_DANGLING(pushDeletep(exp), exp);
                        }
                    });
                }
                refvarp->direction(VDirection::REF);
                refvarp->funcLocal(true);
                refvarp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
                randomizeFuncp->addDeclsp(refvarp);
                if (withp) {
                    FileLine* const fl = exprp->fileline();
                    AstVar* const prevVarp
                        = new AstVar{fl, VVarType::BLOCKTEMP, "__Vprev"s + std::to_string(argn),
                                     exprp->dtypep()};
                    prevVarp->funcLocal(true);
                    prevVarp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
                    randomizeFuncp->addDeclsp(prevVarp);
                    randomizeFuncp->addStmtsp(
                        new AstAssign{fl, new AstVarRef{fl, prevVarp, VAccess::WRITE},
                                      new AstVarRef{fl, refvarp, VAccess::READ}});
                    restoreStmtsp = AstNode::addNextNull(
                        restoreStmtsp,
                        new AstAssign{fl, new AstVarRef{fl, refvarp, VAccess::WRITE},
                                      new AstVarRef{fl, prevVarp, VAccess::READ}});
                }

                const size_t width = exprp->width();
                basicMethodp->addPinsp(
                    new AstVarRef{exprp->fileline(), refvarp, VAccess::READWRITE});

                basicMethodp->addPinsp(
                    new AstConst{nodep->fileline(), AstConst::Unsized64{}, width});
                basicMethodp->dtypeSetBit();

                basicStmtsp = AstNode::addNextNull(
                    basicStmtsp,
                    new AstAssign{
                        nodep->fileline(),
                        new AstVarRef{nodep->fileline(), randomizeFuncp->fvarp(), VAccess::WRITE},
                        new AstAnd{nodep->fileline(),
                                   new AstVarRef{nodep->fileline(), randomizeFuncp->fvarp(),
                                                 VAccess::READ},
                                   basicMethodp}});
            }
            if (basicStmtsp) randomizeFuncp->addStmtsp(basicStmtsp);
            if (withp) {
                FileLine* const fl = nodep->fileline();
                withCapturep = std::make_unique<CaptureVisitor>(withp->exprp(), m_modp, nullptr);
                withCapturep->addFunctionArguments(randomizeFuncp);
                AstNodeExpr* const solverCallp = m_solverp->lowerStdRandomizeWith(
                    nodep, randomizeFuncp, withp->exprp()->unlinkFrBackWithNext(), stdrandp);
                AstVar* const fvarp = randomizeFuncp->fvarp();
                AstNodeExpr* const andExprp
                    = new AstAnd{fl, new AstVarRef{fl, fvarp, VAccess::READ}, solverCallp};
                randomizeFuncp->addStmtsp(
                    new AstAssign{fl, new AstVarRef{fl, fvarp, VAccess::WRITE}, andExprp});
                if (restoreStmtsp) {
                    randomizeFuncp->addStmtsp(
                        new AstIf{fl, new AstLogNot{fl, new AstVarRef{fl, fvarp, VAccess::READ}},
                                  restoreStmtsp});
                }
                // Remove With nodes as processed
                VL_DO_DANGLING(withp->unlinkFrBack()->deleteTree(), withp);
            }
            // Replace the node with a call to that function
            nodep->name(randomizeFuncp->name());
            nodep->taskp(randomizeFuncp);
            nodep->dtypeFrom(randomizeFuncp->dtypep());
            if (VN_IS(m_modp, Class)) nodep->classOrPackagep(m_modp);
            if (withCapturep) nodep->addArgsp(withCapturep->getArgs());
            UINFOTREE(9, nodep, "", "std::rnd-call");
            UINFOTREE(9, randomizeFuncp, "", "std::rnd-func");
            return;
        }
        handleRandomizeArgs(nodep);

        AstWith* const withp = nodep->withp();
        if (!withp) {
            iterateChildren(nodep);
            wrapRandomizeCallWithNullGuard(nodep);
            return;
        }
        withp->unlinkFrBack();
        iterateChildren(nodep);

        AstClass* classp = nullptr;
        if (AstMethodCall* const callp = VN_CAST(nodep, MethodCall)) {
            const AstNodeDType* const fromDTypep = callp->fromp()->dtypep();
            UASSERT_OBJ(fromDTypep, callp->fromp(), "Object dtype is not linked");
            const AstClassRefDType* const classrefdtypep
                = VN_CAST(fromDTypep->skipRefp(), ClassRefDType);
            UASSERT_OBJ(classrefdtypep, callp->fromp(),
                        "Randomize called on expression of non-class type "
                            << fromDTypep->skipRefp()->prettyDTypeNameQ()
                            << " (it should be detected earlier)");
            classp = classrefdtypep->classp();
            UASSERT_OBJ(classp, classrefdtypep, "Class type is unlinked to its ref type");
        } else {
            classp = VN_CAST(m_modp, Class);
            UASSERT_OBJ(classp, m_modp, "Module not class, should have failed in V3Width");
        }
        if (classp->user1()) {
            // We need to first ensure that the class constraints are transformed
            // NOTE: This is safe only because AstClass visit function overwrites all
            // nesting-dependent state variables
            iterate(classp);
        }

        AstFunc* const randomizeFuncp = V3Randomize::newRandomizeFunc(
            m_memberMap, classp, m_inlineUniqueNames.get(nodep), false);

        // A base-handle `randomize() with` must still reach a derived
        // pre/post_randomize. Route them through per-class virtual wrappers
        // when the static handle type participates in inheritance.
        const std::pair<bool, bool> prePostWrap = classp->isExtended()
                                                      ? buildPrePostVirtualWrappers(classp)
                                                      : std::pair<bool, bool>{false, false};
        if (prePostWrap.first) {
            addVirtualPrePostCall(randomizeFuncp, classp, "pre_randomize");
        } else {
            addPrePostCall(classp, randomizeFuncp, "pre_randomize");
        }

        // Call nested pre_randomize on rand class-type members (IEEE 18.4.1)
        if (classHasRandClassMembers(classp)) {
            AstTask* const preTaskp = getCreateNestedCallbackTask(classp, "pre");
            if (!preTaskp->stmtsp()) {
                populateNestedCallbackTask(preTaskp, classp, "pre_randomize");
            }
            randomizeFuncp->addStmtsp((new AstTaskRef{nodep->fileline(), preTaskp})->makeStmt());
        }

        // Detach the expression and prepare variable copies
        // (randomize() in class method is a FuncRef, not a MethodCall)
        const CaptureVisitor captured{withp->exprp(), m_modp, classp, !VN_IS(nodep, MethodCall)};
        // Add function arguments
        captured.addFunctionArguments(randomizeFuncp);

        // __VBasicRand runs before the solver, so save the random variables first, to
        // restore them if randomize() fails
        AstNodeStmt* const restoresp = addSaveRandVars(randomizeFuncp, classp);

        AstFunc* const basicRandomizeFuncp
            = V3Randomize::newRandomizeFunc(m_memberMap, classp, BASIC_RANDOMIZE_FUNC_NAME);
        AstFuncRef* const basicRandomizeFuncCallp
            = new AstFuncRef{nodep->fileline(), basicRandomizeFuncp};

        // Constraint setup and solver calls, which also set the return value
        m_solverp->lowerInlineRandomize(nodep, classp, randomizeFuncp,
                                        withp->exprp()->unlinkFrBackWithNext(),
                                        captured.getThisp(), basicRandomizeFuncCallp);
        addRestoreIfFailed(randomizeFuncp, restoresp);

        // Call nested post_randomize on rand class-type members (IEEE 18.4.1)
        AstNodeStmt* postp = nullptr;
        if (classHasRandClassMembers(classp)) {
            AstTask* const postTaskp = getCreateNestedCallbackTask(classp, "post");
            if (!postTaskp->stmtsp()) {
                populateNestedCallbackTask(postTaskp, classp, "post_randomize");
            }
            postp = (new AstTaskRef{nodep->fileline(), postTaskp})->makeStmt();
        }
        postp = AstNode::addNextNull(postp, prePostWrap.second
                                                ? newVirtualPrePostCall(classp, "post_randomize")
                                                : newPrePostCall(classp, "post_randomize"));
        addPostRandomizeStmts(randomizeFuncp, postp);

        // Replace the node with a call to that function
        nodep->name(randomizeFuncp->name());
        nodep->addArgsp(captured.getArgs());
        nodep->taskp(randomizeFuncp);
        nodep->dtypeFrom(randomizeFuncp->dtypep());
        nodep->classOrPackagep(classp);
        UINFO(9, "Added `%s` randomization procedure");
        wrapRandomizeCallWithNullGuard(nodep);
        VL_DO_DANGLING(withp->deleteTree(), withp);
    }
    void visit(AstConstraint* nodep) override {
        VL_RESTORER(m_constraintp);
        m_constraintp = nodep;
        iterateChildren(nodep);
    }
    void visit(AstCMethodHard* nodep) override {
        iterateChildren(nodep);
        if (m_constraintp) m_solverp->lowerConstraintMethod(m_modp, m_constraintp, nodep);
    }
    void visit(AstNodeStmt* nodep) override {
        VL_RESTORER(m_stmtp);
        m_stmtp = nodep;
        iterateChildren(nodep);
    }
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit RandomizeVisitor(AstNetlist* nodep)
        : m_inlineUniqueNames{"__Vrandwith"}
        , m_solverp{v3Global.solverBackendp()->newLowering(m_memberMap, m_uniqueNames, m_modeVars,
                                                           deleter())} {
        createRandomizeClassVars(nodep);
        // Flag local constraint leaves as solver-owned so __VBasicRand skips them.
        // Runs before any class is lowered. Only a randomized class counts, and
        // only a leaf owned by the constraint's own class: a leaf reached through
        // a global constraint stays basic-randomized so a standalone randomize()
        // of its type still randomizes it (issue #7833); a class-typed sub-object
        // is skipped so its own members are still basic-randomized.
        nodep->foreach([&](AstClass* const classp) {
            if (!classp->user1()) return;
            classp->foreachMember([&](AstClass* const ownerClassp, AstConstraint* const constrp) {
                constrp->foreach([&](AstMemberRef* const memberRefp) {
                    AstVar* const varp = memberRefp->varp();
                    if (VN_IS(varp->dtypep()->skipRefp(), ClassRefDType)) return;
                    if (VN_AS(varp->user2p(), NodeModule) != ownerClassp) return;
                    if (!varp->user3()) varp->user3(true);
                });
            });
        });

        iterate(nodep);
        nodep->foreach([&](AstConstraint* constrp) {
            VL_DO_DANGLING(pushDeletep(constrp->unlinkFrBack()), constrp);
        });
    }
    ~RandomizeVisitor() override = default;
};

//######################################################################
// Randomize method class functions

void V3Randomize::randomizeNetlist(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    {
        const RandomizeMarkVisitor markVisitor{nodep};
        const RandomizeVisitor randomizeVisitor{nodep};
    }
    V3Global::dumpCheckGlobalTree("randomize", 0, dumpTreeEitherLevel() >= 3);
}

AstFunc* V3Randomize::newRandomizeFunc(VMemberMap& memberMap, AstClass* nodep,
                                       const std::string& name, bool allowVirtual,
                                       bool childDType) {
    AstFunc* funcp = VN_AS(memberMap.findMember(nodep, name), Func);
    if (!funcp) {
        v3Global.useRandomizeMethods(true);
        if (childDType) {
            funcp = new AstFunc{nodep->fileline(), name, VFlagChildDType{},
                                new AstBasicDType{nodep->fileline(), VBasicDTypeKwd::INT}};
        } else {
            // IEEE says int return of 0/1
            funcp = new AstFunc{nodep->fileline(), name,
                                nodep->findBitDType(32, 32, VSigning::SIGNED)};
        }
        funcp->fileline()->warnOff(V3ErrorCode::NORETURN, true);
        funcp->classMethod(true);
        funcp->isVirtual(allowVirtual && nodep->isExtended());
        nodep->addMembersp(funcp);
        memberMap.insert(nodep, funcp);
    }
    return funcp;
}

AstFunc* V3Randomize::newRandomizeStdFunc(AstNodeModule* nodep, const std::string& name) {
    AstFunc* funcp = nullptr;
    v3Global.useRandomizeMethods(true);
    funcp = new AstFunc{nodep->fileline(), name, nodep->findBitDType(32, 32, VSigning::SIGNED)};
    if (VN_IS(nodep, Class)) {
        funcp->classMethod(true);
    } else {
        funcp->classMethod(true);
        funcp->isStatic(true);
    }
    nodep->addStmtsp(funcp);
    return funcp;
}

AstFunc* V3Randomize::newSRandomFunc(VMemberMap& memberMap, AstClass* nodep) {
    AstClass* const basep = nodep->baseMostClassp();
    AstFunc* funcp = VN_AS(memberMap.findMember(basep, "srandom"), Func);
    if (!funcp) {
        v3Global.useRandomizeMethods(true);
        AstNodeDType* const dtypep
            = basep->findBitDType(32, 32, VSigning::SIGNED);  // IEEE says argument 0/1
        AstVar* const ivarp = new AstVar{basep->fileline(), VVarType::MEMBER, "seed", dtypep};
        ivarp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
        ivarp->funcLocal(true);
        ivarp->direction(VDirection::INPUT);
        funcp = new AstFunc{basep->fileline(), "srandom"};
        funcp->addDeclsp(ivarp);
        funcp->classMethod(true);
        funcp->isVirtual(false);
        basep->addMembersp(funcp);
        memberMap.insert(basep, funcp);
        // For std::process, seed the per-process RNG via m_process->srandom()
        // For regular classes, seed the per-object RNG via __Vm_rng
        AstCStmt* const cstmtp = new AstCStmt{basep->fileline()};
        if (basep->name() == "process") {
            cstmtp->add("m_process->srandom(");
        } else {
            cstmtp->add("__Vm_rng.srandom(");
            basep->needRNG(true);
        }
        cstmtp->add(new AstVarRef{basep->fileline(), ivarp, VAccess::READ});
        cstmtp->add(");");
        funcp->addStmtsp(cstmtp);
    }
    return funcp;
}
