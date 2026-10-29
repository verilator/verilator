// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Replicate modules for parameterization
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
// PARAM TRANSFORMATIONS:
//   Top down traversal:
//      For each cell:
//          If parameterized,
//              Determine all parameter widths, constant values.
//              (Interfaces also matter, as if a module is parameterized
//              this effectively changes the width behavior of all that
//              reference the iface.)
//
//              Clone module cell calls, renaming with __{par1}_{par2}_...
//              Substitute constants for cell's module's parameters.
//              Relink pins and cell and ifacerefdtype to point to new module.
//
//              Also clone the module for each instance if a class in it, or below
//              it, differs between the instances, see ParamInstanceClassVisitor.
//
//              For interface Parent's we have the AstIfaceRefDType::cellp()
//              pointing to this module.  If that parent cell's interface
//              module gets parameterized, AstIfaceRefDType::cloneRelink
//              will update AstIfaceRefDType::cellp(), and V3LinkDot will
//              see the new interface.
//
//              However if a submodule's AstIfaceRefDType::ifacep() points
//              to the old (unparameterized) interface and needs correction.
//              To detect this we must walk all pins looking for interfaces
//              that the parent has changed and propagate down.
//
//          Then process all modules called by that cell.
//          (Cells never referenced after parameters expanded must be ignored.)
//
//      Arrayed instances of modules and interfaces are expanded into their
//      elements before the above, each element knowing its position in the
//      array (for V3Width to select its part of the port connections).
//      Interface array ports are split into a variable for each element.
//
//   After we complete parameters, the varp's will be wrong (point to old module)
//   and must be relinked.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Param.h"

#include "V3Case.h"
#include "V3Const.h"
#include "V3EmitV.h"
#include "V3HierBlock.h"
#include "V3LinkDotIfaceCapture.h"
#include "V3MemberMap.h"
#include "V3Os.h"
#include "V3Parse.h"
#include "V3Simulate.h"
#include "V3Stats.h"
#include "V3Unroll.h"
#include "V3Width.h"

#include <cctype>
#include <cstdlib>
#include <deque>
#include <map>
#include <memory>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

static void cleanTwoStateParamValue(AstVar* varp) {
    if (AstNodeExpr* const valuep = VN_CAST(varp->valuep(), NodeExpr)) {
        if (varp->dtypep() || VN_IS(valuep, ConsStruct)) {
            SimulateVisitor::cleanTwoStateValue(valuep, varp->dtypep());
        }
    }
}

// Walk a class-typed node through typedef/RefDType chains to its ClassRefDType, or null.
static AstClassRefDType* classRefDTypeOfNode(AstNode* nodep) {
    while (AstTypedef* const tdp = VN_CAST(nodep, Typedef)) nodep = tdp->subDTypep();
    AstNodeDType* const dtp = VN_CAST(nodep, NodeDType);
    return dtp ? VN_CAST(dtp->skipRefOrNullp(), ClassRefDType) : nullptr;
}

// Instance path without the empty names of unnamed generate blocks, as V3LinkDot has no scope
// for them
static string defparamPath(const string& path) {
    string result;
    for (const string& name : VString::split(path, '.')) result = VString::dot(result, ".", name);
    return result;
}

//######################################################################
// Hierarchical block and parameter db (modules without parameters are also handled)

class ParameterizedHierBlocks final {
    using HierBlockOptsByOrigName = std::multimap<std::string, const V3HierarchicalBlockOption*>;
    using HierMapIt = HierBlockOptsByOrigName::const_iterator;
    using HierBlockModMap = std::map<const std::string, AstNodeModule*>;
    using ParamConstMap = std::map<const std::string, std::unique_ptr<AstConst>>;
    using GParamsMap = std::map<const std::string, AstVar*>;  // key:parameter name value:parameter

    // MEMBERS
    const bool m_hierSubRun;  // Is in sub-run for hierarchical verilation
    // key:Original module name, value:HiearchyBlockOption*
    // If a module is parameterized, the module is uniquified to overridden parameters.
    // This is why HierBlockOptsByOrigName is multimap.
    HierBlockOptsByOrigName m_hierBlockOptsByOrigName;
    // key:mangled module name, value:AstNodeModule*
    HierBlockModMap m_hierBlockMod;
    // Overridden parameters of the hierarchical block
    std::map<const V3HierarchicalBlockOption*, ParamConstMap> m_hierParams;
    // Parameter variables of hierarchical blocks
    std::map<const std::string, GParamsMap> m_modParams;
    // Formals declared without a type, whose type is that of the assigned value
    std::set<const AstVar*> m_untypedParams;

    // METHODS

public:
    ParameterizedHierBlocks(const V3HierBlockOptSet& hierOpts, AstNetlist* nodep)
        // A type parameter file only describes a child's own types; the final consolidation
        // run has none, but must still substitute the libraries it consumes.
        : m_hierSubRun{!v3Global.opt.hierBlocks().empty() || v3Global.opt.hierChild()} {
        for (const auto& hierOpt : hierOpts) {
            m_hierBlockOptsByOrigName.emplace(hierOpt.second.origName(), &hierOpt.second);
            const V3HierarchicalBlockOption::ParamStrMap& params = hierOpt.second.params();
            ParamConstMap& consts = m_hierParams[&hierOpt.second];
            for (const auto& pItr : params) {
                std::unique_ptr<AstConst> constp{AstConst::parseParamLiteral(
                    new FileLine{FileLine::builtInFilename()}, pItr.second)};
                UASSERT(constp, pItr.second << " is not a valid parameter literal");
                const bool inserted = consts.emplace(pItr.first, std::move(constp)).second;
                UASSERT(inserted, pItr.first << " is already added");
            }
            // origName may be already registered, but it's fine.
            m_modParams.insert({hierOpt.second.origName(), {}});
        }
        for (AstNodeModule* const modp : nodep->modulespList()) {
            if (hierOpts.find(modp->name()) != hierOpts.end()) {
                m_hierBlockMod.emplace(modp->name(), modp);
            }
            // Recursive hierarchical module may change its name, so we have to match its origName.
            // Collect values from recursive cloned module as parameters in the top module could be
            // overridden.
            const string actualModName = modp->recursiveClone() ? modp->origName() : modp->name();
            const auto defParamIt = m_modParams.find(actualModName);
            if (defParamIt != m_modParams.end()) {
                // modp is the original of parameterized hierarchical block
                for (AstNode* const stmtp : modp->stmtspList()) {
                    if (AstVar* const varp = VN_CAST(stmtp, Var)) {
                        if (varp->isGParam()) defParamIt->second.emplace(varp->name(), varp);
                        // Recorded before V3Param resolves the type from the assigned value.
                        const AstBasicDType* const dtypep
                            = VN_CAST(varp->childDTypep(), BasicDType);
                        if (varp->isGParam() && dtypep && dtypep->implicit()) {
                            m_untypedParams.emplace(varp);
                        }
                    }
                }
            }
        }
    }
    bool hierSubRun() const { return m_hierSubRun; }
    bool isHierBlock(const string& origName) const {
        return m_hierBlockOptsByOrigName.find(origName) != m_hierBlockOptsByOrigName.end();
    }
    AstNodeModule* findByParams(const string& origName, AstPin* firstPinp,
                                const AstNodeModule* modp) {
        UASSERT(isHierBlock(origName), origName << " is not hierarchical block");
        // This module is a hierarchical block. Need to replace it by the --lib-create wrapper.
        const std::pair<HierMapIt, HierMapIt> candidates
            = m_hierBlockOptsByOrigName.equal_range(origName);
        const auto paramsIt = m_modParams.find(origName);
        UASSERT_OBJ(paramsIt != m_modParams.end(), modp, origName << " must be registered");
        // An untyped parameter takes the type of its value, but libraries are distinguished
        // only by parameter values. This is a pin whose value equals that of a library or the
        // default, but whose type differs.
        const AstPin* typeMismatchPinp = nullptr;
        HierMapIt hierIt;
        for (hierIt = candidates.first; hierIt != candidates.second; ++hierIt) {
            bool found = true;
            size_t paramIdx = 0;
            const ParamConstMap& params = m_hierParams[hierIt->second];
            UASSERT(params.size() == hierIt->second->params().size(), "not match");
            for (AstPin* const pinp : VNList<AstPin>{firstPinp}) {
                if (!pinp->exprp()) continue;
                if (const AstVar* const modvarp = pinp->modVarp()) {
                    AstConst* const constp = VN_AS(pinp->exprp(), Const);
                    UASSERT_OBJ(constp, pinp,
                                "parameter for a hierarchical block must have been constified");
                    const auto paramIt = paramsIt->second.find(modvarp->name());
                    UASSERT_OBJ(paramIt != paramsIt->second.end(), modvarp, "must be registered");
                    const bool untyped = m_untypedParams.count(paramIt->second);
                    AstConst* const defValuep = VN_CAST(paramIt->second->valuep(), Const);
                    if (defValuep && areSame(constp, defValuep)) {
                        if (!untyped || constp->sameValueType(defValuep)) {
                            UINFO(5, "Setting default value of " << constp << " to " << modvarp);
                            continue;  // Skip this parameter because setting the same value
                        }
                        typeMismatchPinp = pinp;
                    }
                    const auto pIt = vlstd::as_const(params).find(modvarp->name());
                    UINFO(5, "Comparing " << modvarp->name() << " " << constp);
                    if (pIt == params.end() || paramIdx >= params.size()
                        || !areSame(constp, pIt->second.get())) {
                        found = false;
                        break;
                    }
                    if (untyped && !constp->sameValueType(pIt->second.get())) {
                        typeMismatchPinp = pinp;
                        found = false;
                        break;
                    }
                    UINFO(5, "Matched " << modvarp->name() << " " << constp << " and "
                                        << pIt->second.get());
                    ++paramIdx;
                }
            }
            if (found && paramIdx == hierIt->second->params().size()) break;
        }
        if (hierIt == candidates.second && typeMismatchPinp) {
            typeMismatchPinp->v3warn(
                E_UNSUPPORTED, "Unsupported: Untyped parameter "
                                   << typeMismatchPinp->modVarp()->prettyNameQ()
                                   << " of hierarchical block " << AstNode::prettyNameQ(origName)
                                   << " given equal values of different width or"
                                      " signedness");
            return nullptr;
        }
        UASSERT_OBJ(hierIt != candidates.second, firstPinp, "No --lib-create wrapper found");
        // parameter settings will be removed in the bottom of caller visitCell().
        const HierBlockModMap::const_iterator modIt
            = m_hierBlockMod.find(hierIt->second->mangledName());
        UASSERT_OBJ(modIt != m_hierBlockMod.end(), firstPinp,
                    hierIt->second->mangledName() << " is not found");

        const auto it = vlstd::as_const(m_hierBlockMod).find(hierIt->second->mangledName());
        if (it == m_hierBlockMod.end()) return nullptr;
        return it->second;
    }
    static bool areSame(AstConst* pinValuep, AstConst* hierOptParamp) {
        if (pinValuep->isString()) {
            return pinValuep->num().toString() == hierOptParamp->num().toString();
        }

        if (hierOptParamp->isDouble()) {
            double var;
            if (pinValuep->isDouble()) {
                var = pinValuep->num().toDouble();
            } else {  // Cast from integer to real
                V3Number varNum{pinValuep, V3Number::Double{}, 0.0};
                varNum.opIToRD(pinValuep->num());
                var = varNum.toDouble();
            }
            return V3Number::epsilonEqual(var, hierOptParamp->num().toDouble());
        }
        // Now integer type is assumed
        // Bitwidth of hierOptParamp is accurate because V3Width already calculated in the
        // previous run. Bitwidth of pinValuep is before width analysis, so pinValuep is casted
        // to hierOptParamp width.
        V3Number varNum{pinValuep, hierOptParamp->num().width()};
        if (pinValuep->isDouble()) {  // Need to cast to int
            // Parameter is actually an integral type, but passed value is floating point.
            // Conversion from real to integer uses rounding in V3Width.cpp
            varNum.opRToIRoundS(pinValuep->num());
        } else if (pinValuep->isSigned()) {
            varNum.opExtendS(pinValuep->num(), pinValuep->num().width());
        } else {
            varNum.opAssign(pinValuep->num());
        }
        return varNum.isCaseEq(hierOptParamp->num());
    }
};

// A pin through a generate block, unlinked before V3Param elaborates it (see ParamTop)
static AstVarXRef* unlinkedGenBlockPinRef(AstNode* exprp) {
    while (const AstNodePreSel* const selp = VN_CAST(exprp, NodePreSel)) exprp = selp->fromp();
    AstVarXRef* const xrefp = VN_CAST(exprp, VarXRef);
    return xrefp && !xrefp->varp() && xrefp->containsGenBlock() ? xrefp : nullptr;
}

//######################################################################
// Find if a module has a class, in it or below it, that differs between instances of the module

class ParamInstanceClassVisitor final : public VNVisitorConst {
    // Each instance declares its own class (IEEE 1800-2023 6.22), but all instances of a module
    // share the class's code and static variables. A class with a static variable or constraint,
    // or that uses its instance, needs a copy of the module for each instance. Any other class
    // works the same if shared, except that the objects of all instances are of one type.

    // STATE - across all visitors
    std::unordered_map<const AstNodeModule*, bool> m_modFounds;  // Whether module needs copies

    // STATE - for current visit position (use VL_RESTORER)
    bool m_found = false;  // Found in the current module
    const AstClass* m_classp = nullptr;  // Class, also while in a task of the module it calls
    std::unordered_set<const AstNode*> m_localps;  // Variables and tasks seen under m_classp
    std::unordered_multimap<std::string, AstNodeFTask*> m_taskps;  // Tasks seen, by name
    // Calls not linked yet, by name, and the class with the call
    std::vector<std::pair<std::string, const AstClass*>> m_unlinkedCalls;

    // METHODS
    void inTask(AstNodeFTask* taskp) {
        // A context import runs in the scope declaring it (IEEE 1800-2023 35.5.3)
        if (taskp->dpiContext()) m_found = true;
        if (m_localps.insert(taskp).second) iterateChildrenConst(taskp);
    }

    // VISITORS
    void visit(AstClass* nodep) override {
        VL_RESTORER(m_classp);
        m_classp = nodep;
        iterateChildrenConst(nodep);
    }
    void visit(AstCell* nodep) override {
        // A module below can only be copied for each instance if this one is
        m_found = m_found || inModule(nodep->modp());
    }
    void visit(AstVar* nodep) override {
        if (!m_classp) return;
        m_localps.insert(nodep);
        // The static members of a covergroup are those created for it, not worth a copy
        if (nodep->lifetime().isStatic() && !nodep->isParam()
            && !(m_classp->isCovergroup() && nodep->isClassMember())) {
            m_found = true;
        }
        iterateChildrenConst(nodep);
    }
    void visit(AstConstraint* nodep) override {
        if (nodep->isStatic()) m_found = true;  // Its constraint_mode() is static
        iterateChildrenConst(nodep);
    }
    void visit(AstVarRef* nodep) override {
        // Parameters are the same in each instance, as other values make another module
        const AstVar* const varp = nodep->varp();
        if (m_classp && !nodep->classOrPackagep() && !varp->isParam() && !m_localps.count(varp)) {
            m_found = true;
        }
    }
    void visit(AstVarXRef* nodep) override {
        // Relative to the instance, unless from '$root'
        if (m_classp && !VString::startsWith(nodep->dotted(), "$root")) m_found = true;
    }
    void visit(AstDelay* nodep) override {
        // Of the default clocking of the instance
        if (m_classp && nodep->isCycleDelay()) m_found = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstClassExtends* nodep) override {
        if (nodep->argsp()) m_found = true;  // Not linked yet, so may refer to the instance
        iterateChildrenConst(nodep);
    }
    void visit(AstScopeName*) override {
        if (m_classp) m_found = true;  // For '%m'
    }
    void visit(AstNodeFTaskRef* nodep) override {
        // Relative to the instance, unless of a class or package, or from '$root'
        if (m_classp && !nodep->classOrPackagep()
            && !VString::startsWith(nodep->dotted(), "$root")) {
            if (AstNodeFTask* const taskp = nodep->taskp()) {
                inTask(taskp);
            } else if (!nodep->dotted().empty()) {
                m_found = true;  // By a hierarchical name
            } else if (VN_IS(nodep, FuncRef) || VN_IS(nodep, TaskRef)) {
                m_unlinkedCalls.emplace_back(nodep->name(), m_classp);
            }
        }
        iterateChildrenConst(nodep);
    }
    void visit(AstNodeFTask* nodep) override {
        m_taskps.emplace(nodep->name(), nodep);
        if (m_classp) inTask(nodep);
    }
    void visit(AstNodeProcedure* nodep) override {
        if (m_classp) iterateChildrenConst(nodep);  // Initial value of a member
    }
    void visit(AstNode* nodep) override {
        if (!m_found) iterateChildrenConst(nodep);
    }

public:
    // METHODS
    bool inModule(AstNodeModule* modp) {
        // Instances of an interface still share its classes, unlike IEEE 1800-2023 6.22, as a
        // virtual interface may refer to any instance. Instances of a hierarchical block are
        // models of their own.
        if (!VN_IS(modp, Module) || modp->hierBlock()) return false;
        const auto pair = m_modFounds.emplace(modp, false);
        bool& found = pair.first->second;  // Stays valid as others are added
        if (!pair.second) return found;  // Searched, or being searched
        VL_RESTORER(m_found);
        VL_RESTORER(m_classp);
        VL_RESTORER_CLEAR(m_localps);
        VL_RESTORER_CLEAR(m_taskps);
        VL_RESTORER_CLEAR(m_unlinkedCalls);
        m_found = false;
        iterateChildrenConst(modp);
        // If a base of the class has parameters, V3LinkDot only links the call once specialized,
        // to an inherited method if any, else to a task of the module
        while (!m_unlinkedCalls.empty()) {
            m_classp = m_unlinkedCalls.back().second;
            const auto range = m_taskps.equal_range(m_unlinkedCalls.back().first);
            m_unlinkedCalls.pop_back();
            for (auto it = range.first; it != range.second; ++it) inTask(it->second);
        }
        found = m_found;
        return found;
    }
};

//######################################################################
// Remove parameters from cells and build new modules

// True if every use of this definition elaborates a clone, leaving it a template.
static bool elaboratesOnClones(const AstNodeModule* modp) {
    if (const AstClass* const classp = VN_CAST(modp, Class)) return classp->hasGParam();
    return VN_IS(modp, Module) || VN_IS(modp, Iface);
}

// The same-named member of the default clone of the class template declaring memberp
template <typename T>
static T* defaultCloneMember(VMemberMap& memberMap, const T* memberp) {
    const AstClass* const templatep = AstNode::cast<AstClass>(memberp->aboveLoopp());
    if (!templatep || !templatep->hasGParam()) return nullptr;
    const AstClass* const clonep = AstNode::cast<AstClass>(templatep->user4p());
    if (!clonep) return nullptr;
    T* const newp = AstNode::cast<T>(memberMap.findMember(clonep, memberp->name()));
    UASSERT_OBJ(newp, memberp, "Default clone lacks member");
    return newp;
}

class ParamProcessor final {
    // NODE STATE - Local
    //   AstVar::user3()        // int    Global parameter number (for naming new module)
    //                          //        (0=not processed, 1=iterated, but no number,
    //                          //         65+ parameter numbered)
    //   AstVar::user4()        // int    1-based position among parameters and ifc ports
    //   AstParamTypeDType::user4() // int    1-based position, as above
    // NODE STATE - Shared with ParamVisitor
    //   AstNodeModule::user2() // bool   True if processed
    //   AstGenFor::user2()     // bool   True if processed
    //   AstVar::user2()        // bool   True if constant propagated
    //   AstIfaceRefDType::user2()      // bool   True if visited
    //   AstClassRefDType::user2()      // bool   True if visited
    //   AstNodeModule:user4p() // AstNodeModule* Class template's default specialization
    const VNUser2InUse m_inuser2;
    const VNUser3InUse m_inuser3;
    const VNUser4InUse m_inuser4;
    // User1 used by constant function simulations

    // TYPES
    // Note may have duplicate entries
    using IfaceRefRefs = std::deque<std::pair<AstIfaceRefDType*, AstIfaceRefDType*>>;

    // STATE
    using CloneMap = std::unordered_map<const AstNode*, AstNode*>;
    struct ModInfo final {
        AstNodeModule* const m_modp;  // Module with specified name
        CloneMap m_cloneMap;  // Map of old-varp -> new cloned varp
        explicit ModInfo(AstNodeModule* modp)
            : m_modp{modp} {}
    };
    // Hash of created module flavors by source class (nullptr for a module) and name. Only looked
    // up by key, never iterated, so the pointer does not affect output order.
    std::map<std::pair<const AstNodeModule*, std::string>, ModInfo> m_modNameMap;

    std::map<const std::string, std::string>
        m_longMap;  // Hash of very long names to unique identity number
    std::set<std::string> m_longSuffixes;  // Digest suffixes used by m_longMap

    // All module names that are loaded from source code
    // Generated modules by this visitor is not included
    VStringSet m_allModuleNames;

    std::map<const std::string, std::string> m_valueNames;  // Parameter value text to its name
    std::set<std::string> m_valueSuffixes;  // Digest suffixes used by m_valueNames
    // Number of digest hex digits in a name. With 8 digits, a collision between names made in
    // different runs, such as those of different hierarchical blocks, is unlikely. Within one
    // run, digestSuffix resolves a collision by lengthening the later text's suffix, which can
    // then differ between runs.
    static constexpr std::string::size_type DIGEST_DIGITS = 8;

    const AstNodeModule* m_modp = nullptr;  // Current module being processed

    // Database to get lib-create wrapper that matches parameters in hierarchical Verilation
    ParameterizedHierBlocks m_hierBlocks;
    // Default parameter values key:parameter name, value:default value (can be nullptr)
    using DefaultValueMap = std::map<std::string, AstNode*>;
    // Default parameter values of hierarchical blocks
    std::map<AstNodeModule*, DefaultValueMap> m_defaultParameterValues;
    // Module -> a defparam in it or below it, or nullptr (see nestedDefparamp)
    std::map<const AstNodeModule*, const AstPin*> m_nestedDefparamps;
    // "instance.parameter" path -> value of a defparam, see ParamVisitor::visit(AstDefParam)
    std::unordered_map<std::string, AstNodeExpr*> m_defparamValues;
    ParamInstanceClassVisitor m_instanceClasses;  // Modules to copy for each instance
    // Name of such a module's copies without the instance's number -> instances seen
    std::unordered_map<std::string, int> m_instanceCounts;
    VNDeleter m_deleter;  // Used to delay deletion of nodes
    // Class default type paramater dependencies
    std::vector<std::pair<AstParamTypeDType*, int>> m_classTypeParams;
    std::unordered_map<AstParamTypeDType*, int> m_paramIndex;

    // Guard against infinite recursion in classTypeMatchesDefaultClone slow path
    std::unordered_set<const AstClass*> m_defaultCloneInProgress;

    std::vector<AstClass*> m_specializedClassps;  // Classes specialized since last drained

    // member names cached for fast lookup
    VMemberMap m_memberMap;

    // Type references in declarations linked to an inherited typedef. Declarations stay in the
    // tree until after ParamClassRefDTypeRelinkVisitor, which reads these.
    std::unordered_set<const AstRefDType*> m_inheritedTypeRefs;
    const AstNodeModule* m_visitModp = nullptr;  // Module whose references ParamVisitor queued
    bool m_visitBaseQueued = false;  // ParamVisitor queued m_visitModp's base, to specialize it
    std::unordered_set<const AstNode*> m_inheritBaseps;  // Bases specialized for a lookup

    // METHODS

    static void makeSmallNames(AstNodeModule* modp) {
        std::vector<int> usedLetter;
        usedLetter.resize(256);
        int declPos = 0;
        // Pass 1, assign first letter to each gparam's name, and its position for sortParamPins
        for (AstNode* const stmtp : modp->stmtspList()) {
            if (AstVar* const varp = VN_CAST(stmtp, Var)) {
                if (varp->isGParam() || varp->isIfaceRef()) {
                    char ch = varp->name()[0];
                    ch = std::toupper(ch);
                    if (ch < 'A' || ch > 'Z') ch = 'Z';
                    varp->user3(usedLetter[static_cast<int>(ch)] * 256 + ch);
                    usedLetter[static_cast<int>(ch)]++;
                    varp->user4(++declPos);
                }
            } else if (AstParamTypeDType* const typep = VN_CAST(stmtp, ParamTypeDType)) {
                const char ch = 'T';
                typep->user3(usedLetter[static_cast<int>(ch)] * 256 + ch);
                usedLetter[static_cast<int>(ch)]++;
                typep->user4(++declPos);
            }
        }
    }
    // Reorder parameter pins as their parameters are declared, returning the new head, so
    // the specialization named from the pins does not depend on the order overrides are given
    static AstPin* sortParamPins(AstNodeModule* srcModp, AstPin* paramsp) {
        if (!paramsp || !paramsp->nextp()) return paramsp;
        std::vector<std::pair<int, AstPin*>> pins;
        for (AstPin* const pinp : VNList<AstPin>{paramsp}) {
            AstNode* const declp
                = pinp->modVarp() ? static_cast<AstNode*>(pinp->modVarp()) : pinp->modPTypep();
            UASSERT_OBJ(declp, pinp, "Parameter pin not linked");
            if (declp->user3() <= 1) makeSmallNames(srcModp);
            UASSERT_OBJ(declp->user4(), pinp, "Parameter pin not to the module's parameter");
            pins.emplace_back(declp->user4(), pinp);
        }
        const auto lessPos = [](const std::pair<int, AstPin*>& a,
                                const std::pair<int, AstPin*>& b) { return a.first < b.first; };
        if (std::is_sorted(pins.begin(), pins.end(), lessPos)) return paramsp;
        VNRelinker relinker;
        for (const std::pair<int, AstPin*>& pin : pins) {
            pin.second->unlinkFrBack(pin.second == paramsp ? &relinker : nullptr);
        }
        std::stable_sort(pins.begin(), pins.end(), lessPos);
        AstPin* sortedp = nullptr;
        for (const std::pair<int, AstPin*>& pin : pins) {
            sortedp = AstNode::addNext(sortedp, pin.second);
        }
        relinker.relink(sortedp);
        return sortedp;
    }
    static string paramSmallName(AstNodeModule* modp, AstNode* varp) {
        if (varp->user3() <= 1) makeSmallNames(modp);
        int index = varp->user3() / 256;
        const char ch = varp->user3() & 255;
        string st = cvtToStr(ch);
        while (index) {
            st += cvtToStr(static_cast<char>((index % 25) + 'A'));
            index /= 26;
        }
        return st;
    }

    template <typename T_Cons>
    static string consItemsString(const T_Cons* consp) {
        string key = "{";
        for (const auto* const itemp : consp->itemspList()) {
            if (itemp->keyp()) key += paramValueString(itemp->keyp()) + ":";
            key += paramValueString(itemp->valuep()) + ",";
        }
        if (consp->defaultp()) key += "default:" + paramValueString(consp->defaultp()) + ",";
        return key + "}";
    }
    // Names of the scopes declaring type 'nodep', as other scopes may have a type of the same
    // name. By name(), as copies of a module may have the same prettyDTypeName().
    static string typeScopeString(const AstNode* nodep) {
        string scope;
        while ((nodep = nodep->aboveLoopp())) {
            if (VN_IS(nodep, NodeModule) || VN_IS(nodep, GenBlock) || VN_IS(nodep, NodeFTask)
                || VN_IS(nodep, NodeBlock)) {
                scope = nodep->name() + "." + scope;
            }
            // Above is only the list of all modules, slow to go through
            if (VN_IS(nodep, NodeModule) && !VN_IS(nodep, Class)) break;
        }
        return scope;
    }
    static string paramValueString(const AstNode* nodep) {
        if (const AstRefDType* const refp = VN_CAST(nodep, RefDType)) {
            nodep = refp->skipRefToNonRefp();
        }
        string key = nodep->name();
        if (const AstIfaceRefDType* const ifrtp = VN_CAST(nodep, IfaceRefDType)) {
            if (ifrtp->cellp() && ifrtp->cellp()->modp()) {
                key = ifrtp->cellp()->modp()->name();
            } else if (ifrtp->ifacep()) {
                key = ifrtp->ifacep()->name();
            } else {
                nodep->v3fatalSrc("Can't parameterize interface without module name");
            }
        } else if (const AstNodeUOrStructDType* const dtypep
                   = VN_CAST(nodep, NodeUOrStructDType)) {
            // By the declared type, as a 4-state copy V3Width makes of it is in the type table
            key = typeScopeString(dtypep->originalOrThisDTypep()) + key + " ";
            key += dtypep->verilogKwd();
            key += " {";
            for (const AstNode* const memberp : dtypep->memberspList()) {
                key += paramValueString(memberp);
                key += ";";
            }
            key += "}";
        } else if (const AstMemberDType* const dtypep = VN_CAST(nodep, MemberDType)) {
            key += " ";
            key += paramValueString(dtypep->subDTypep());
        } else if (const AstBasicDType* const dtypep = VN_CAST(nodep, BasicDType)) {
            if (dtypep->isSigned()) key += " signed";
            if (dtypep->isRanged()) {
                key += "[" + cvtToStr(dtypep->left()) + ":" + cvtToStr(dtypep->right()) + "]";
            }
        } else if (const AstPackArrayDType* const dtypep = VN_CAST(nodep, PackArrayDType)) {
            key += "[";
            key += cvtToStr(dtypep->left());
            key += ":";
            key += cvtToStr(dtypep->right());
            key += "] ";
            key += paramValueString(dtypep->subDTypep());
        } else if (const AstPattern* const patp = VN_CAST(nodep, Pattern)) {
            // A parameter override pattern, keyed before the specialized module types it
            key += "'{";
            for (const AstPatternItem* const memp : patp->itemspList()) {
                if (memp->isDefault()) key += "default";
                if (const AstText* const textp = VN_CAST(memp->keyp(), Text)) {
                    key += textp->text();
                } else if (memp->keyp()) {
                    key += paramValueString(memp->keyp());
                }
                key += ":";
                if (memp->repp()) key += paramValueString(memp->repp()) + "x";
                for (const AstNodeExpr* const valuep : memp->lhsspList()) {
                    key += paramValueString(valuep) + ";";
                }
                key += ",";
            }
            key += "}";
        } else if (const AstConsArray* const consArrayp = VN_CAST(nodep, ConsArray)) {
            // Include the indices and the default, as with a default the items may be sparse
            key += "{";
            for (const AstConsArrayItem* itemp = consArrayp->itemsp(); itemp;
                 itemp = VN_AS(itemp->nextp(), ConsArrayItem)) {
                key += cvtToStr(itemp->index()) + ":" + paramValueString(itemp->valuep()) + ",";
            }
            if (consArrayp->defaultp()) {
                key += "default:" + paramValueString(consArrayp->defaultp()) + ",";
            }
            key += "}";
        } else if (const AstConsStruct* const consp = VN_CAST(nodep, ConsStruct)) {
            key += "{";
            for (const AstConsStructItem* const itemp : consp->itemspList()) {
                key += paramValueString(itemp->valuep());
                key += ",";
            }
            key += "}";
        } else if (const AstConsDynArray* const consp = VN_CAST(nodep, ConsDynArray)) {
            key += consItemsString(consp);
        } else if (const AstConsQueue* const consp = VN_CAST(nodep, ConsQueue)) {
            key += consItemsString(consp);
        } else if (const AstConsAssoc* const consp = VN_CAST(nodep, ConsAssoc)) {
            key += consItemsString(consp);
        } else if (const AstConsWildcard* const consp = VN_CAST(nodep, ConsWildcard)) {
            key += consItemsString(consp);
        } else if (const AstClassRefDType* const classRefp = VN_CAST(nodep, ClassRefDType)) {
            // For parameterized class types, use the original class name (without specialization
            // suffix) plus the actual type parameter values. This ensures equivalent class types
            // get the same string representation regardless of which AST node is used.
            if (classRefp->classp()) {
                const string& className = classRefp->classp()->name();
                const string& origName = classRefp->classp()->origName();
                const bool isSpecialized = (className != origName);
                UINFO(9, "paramValueString ClassRefDType: name="
                             << className << " origName=" << origName
                             << " isSpecialized=" << isSpecialized
                             << " hasParams=" << (classRefp->paramsp() ? "Y" : "N")
                             << " classHasGParam=" << classRefp->classp()->hasGParam());

                if (classRefp->paramsp()) {
                    // ClassRefDType should have been deparameterized (paramsp
                    // consumed) before cellPinCleanup calls paramValueString.
                    classRefp->v3fatalSrc(  // LCOV_EXCL_LINE
                        "ClassRefDType still has paramsp in paramValueString");
                } else {
                    // A specialized class is named in full, to distinguish specializations,
                    // else by origName. Scope distinguishes same-named different classes.
                    key = typeScopeString(classRefp->classp())
                          + (isSpecialized ? className : origName);
                }
            } else {
                // classp() should always be set; unresolved class refs
                // would have errored in LinkDot.
                classRefp->v3fatalSrc(  // LCOV_EXCL_LINE
                    "ClassRefDType has null classp in paramValueString");
            }
        } else if (const AstUnpackArrayDType* const dtypep = VN_CAST(nodep, UnpackArrayDType)) {
            // Name containers by their elements as above, not by prettyDTypeName(), which names
            // classes by parameter values that may be yet to be resolved
            key = paramElemString(dtypep->subDTypep()) + "$" + cvtToStr(dtypep->declRange());
        } else if (const AstQueueDType* const dtypep = VN_CAST(nodep, QueueDType)) {
            key = paramElemString(dtypep->subDTypep()) + "$[$";
            if (dtypep->boundConst()) key += ":" + cvtToStr(dtypep->boundConst());
            key += "]";
        } else if (const AstDynArrayDType* const dtypep = VN_CAST(nodep, DynArrayDType)) {
            key = paramElemString(dtypep->subDTypep()) + "$[]";
        } else if (const AstAssocArrayDType* const dtypep = VN_CAST(nodep, AssocArrayDType)) {
            key = paramElemString(dtypep->subDTypep()) + "$["
                  + paramElemString(dtypep->keyDTypep()) + "]";
        } else if (const AstWildcardArrayDType* const dtypep
                   = VN_CAST(nodep, WildcardArrayDType)) {
            key = paramElemString(dtypep->subDTypep()) + "$[*]";
        } else if (const AstEnumDType* const dtypep = VN_CAST(nodep, EnumDType)) {
            // With the items, as prettyDTypeName() omits them, yet a specialization of a class
            // may declare an enumeration of the same name with other values
            key = typeScopeString(dtypep->originalOrThisDTypep()) + key + " enum {";
            for (const AstEnumItem* const itemp : dtypep->originalOrThisDTypep()->itemspList()) {
                const AstConst* const constp = VN_CAST(itemp->valuep(), Const);
                key += itemp->name() + "=" + (constp ? constp->num().ascii() : "?") + ";";
            }
            key += "}";
        } else if (const AstNodeDType* const dtypep = VN_CAST(nodep, NodeDType)) {
            key += dtypep->prettyDTypeName(true);
        }
        UASSERT_OBJ(!key.empty(), nodep, "Parameter yielded no value string");
        return key;
    }
    // As paramValueString(), for the element or key type of a container
    static string paramElemString(const AstNodeDType* dtypep) {
        // Unlike at the top of a value, a class may be yet to be specialized, so just name it
        const AstClassRefDType* const classRefp
            = VN_CAST(dtypep->skipRefToNonRefp(), ClassRefDType);
        if (classRefp && classRefp->paramsp()) return classRefp->prettyDTypeName(true);
        return paramValueString(dtypep);
    }

    // Return a name suffix for 'text' from its SHA-512 digest. Hierarchical blocks are
    // Verilated in separate runs, where a counter would restart, but the digest is the same in
    // every run. Use the shortest digest prefix of at least DIGEST_DIGITS digits that is not
    // already in 'usedr', and add it to 'usedr'.
    static string digestSuffix(const string& text, std::set<string>& usedr) {
        const string hex = VHashSha512{text}.digestHex();
        // Force collisions of the prefixes -- for testing only
        string::size_type digits = v3Global.opt.debugCollision() ? 1 : DIGEST_DIGITS;
        while (digits < hex.size() && !usedr.insert(hex.substr(0, digits)).second) ++digits;
        return hex.substr(0, digits);
    }
    string paramValueNumber(AstNode* nodep) {
        // All call sites resolve through skipRefToNonRefp() or pass non-DType
        // nodes, so nodep should never be a bare RefDType here.
        if (VN_IS(nodep, RefDType)) {  // LCOV_EXCL_LINE
            nodep->v3fatalSrc("Unexpected RefDType in paramValueNumber");  // LCOV_EXCL_LINE
        }
        // Name the value by its text, which is the same for equal values or types in every run.
        // V3Hasher is unsuitable, as it hashes node pointers, which can differ for equal types.
        // V3Hash of a string is unsuitable, as std::hash varies between C++ libraries.
        const string text = paramValueString(nodep);
        const auto pair = m_valueNames.emplace(text, "");
        if (pair.second) pair.first->second = "z" + digestSuffix(text, m_valueSuffixes);
        return pair.first->second;
    }
    string moduleCalcName(const AstNodeModule* srcModp, const string& longname) {
        string newname = longname;
        if (longname.length() > 30) {
            const auto pair = m_longMap.emplace(longname, "");
            if (pair.second) {
                // We use all upper case above, so lower here can't conflict
                pair.first->second
                    = srcModp->name() + "__pi" + digestSuffix(longname, m_longSuffixes);
            }
            newname = pair.first->second;
        }
        UINFO(4, "Name: " << srcModp->name() << "->" << longname << "->" << newname);
        return newname;
    }

public:
    static AstNodeDType* arraySubDTypep(AstNodeDType* nodep) {
        // If an unpacked array, return the subDTypep under it
        if (const AstUnpackArrayDType* const adtypep = VN_CAST(nodep, UnpackArrayDType)) {
            return adtypep->subDTypep();
        }
        // We have not resolved parameter of the child yet, so still
        // have BracketArrayDType's. We'll presume it'll end up as assignment
        // compatible (or V3Width will complain).
        if (const AstBracketArrayDType* const adtypep = VN_CAST(nodep, BracketArrayDType)) {
            return adtypep->subDTypep();
        }
        return nullptr;
    }
    // Peel all unpacked-array layers to reach the innermost subDTypep.
    // Used for multi-dim iface arrays where port dtype is nested UnpackArrayDType.
    static AstNodeDType* arraySubDTypeDeepp(AstNodeDType* nodep) {
        while (AstNodeDType* const subp = arraySubDTypep(nodep)) nodep = subp;
        return nodep;
    }

private:
    static bool isString(AstNodeDType* nodep) {
        if (AstBasicDType* const basicp = VN_CAST(nodep->skipRefToNonRefp(), BasicDType))
            return basicp->isString();
        return false;
    }
    void collectPins(CloneMap* clonemapp, AstNodeModule* modp) {
        // Grab all I/O so we can remap our pins later
        for (AstNode* const stmtp : modp->stmtspList()) {
            const AstNode* originalParamp = nullptr;
            if (AstVar* const varp = VN_CAST(stmtp, Var)) {
                if (varp->isIO() || varp->isGParam() || varp->isIfaceRef()) {
                    // Cloning saved a pointer to the new node for us, so just follow that link.
                    originalParamp = varp->clonep();
                }
            } else if (AstParamTypeDType* const ptp = VN_CAST(stmtp, ParamTypeDType)) {
                if (ptp->isGParam()) originalParamp = ptp->clonep();
            }
            if (originalParamp) clonemapp->emplace(originalParamp, stmtp);
        }
    }
    void relinkPins(const CloneMap* clonemapp, AstPin* startpinp) {
        for (AstPin* const pinp : VNList<AstPin>{startpinp}) {
            if (pinp->modVarp()) {
                // Find it in the clone structure
                // UINFO(8,"Clone find 0x"<<hex<<(uint32_t)pinp->modVarp());
                const auto cloneiter = clonemapp->find(pinp->modVarp());
                UASSERT_OBJ(cloneiter != clonemapp->end(), pinp,
                            "Couldn't find pin in clone list");
                pinp->modVarp(VN_AS(cloneiter->second, Var));
            } else if (pinp->modPTypep()) {
                const auto cloneiter = clonemapp->find(pinp->modPTypep());
                UASSERT_OBJ(cloneiter != clonemapp->end(), pinp,
                            "Couldn't find pin in clone list");
                pinp->modPTypep(VN_AS(cloneiter->second, ParamTypeDType));
            } else {
                pinp->v3fatalSrc("Not linked?");
            }
        }
    }
    void relinkPinsByName(AstPin* startpinp, AstNodeModule* modp) {
        std::map<const string, AstVar*> nameToPin;
        for (AstNode* const stmtp : modp->stmtspList()) {
            if (AstVar* const varp = VN_CAST(stmtp, Var)) {
                if (varp->isIO() || varp->isGParam() || varp->isIfaceRef()) {
                    nameToPin.emplace(varp->name(), varp);
                }
            }
        }
        for (AstPin* const pinp : VNList<AstPin>{startpinp}) {
            if (const AstVar* const varp = pinp->modVarp()) {
                const auto varIt = vlstd::as_const(nameToPin).find(varp->name());
                UASSERT_OBJ(varIt != nameToPin.end(), varp,
                            "Not found in " << modp->prettyNameQ());
                pinp->modVarp(varIt->second);
            }
        }
    }
    // Return a defparam in the module or below it, including inside generate constructs.
    // Memoized, so each module is searched once.
    const AstPin* nestedDefparamp(const AstNodeModule* modp) {
        const auto pair = m_nestedDefparamps.emplace(modp, nullptr);
        if (!pair.second) return pair.first->second;  // Searched, or being searched
        const AstPin* foundp = nullptr;
        modp->exists([&](const AstCell* cellp) {
            for (const AstPin* pinp = cellp->paramsp(); pinp && !foundp;
                 pinp = VN_AS(pinp->nextp(), Pin)) {
                if (!pinp->paramPath().empty()) foundp = pinp;
            }
            if (!foundp && cellp->modp()) foundp = nestedDefparamp(cellp->modp());
            return foundp != nullptr;
        });
        pair.first->second = foundp;
        return foundp;
    }
    // Check if parameter setting during instantiation is simple enough for hierarchical Verilation
    void checkSupportedParam(AstNodeModule* modp, AstPin* pinp) const {
        // ConsArray is not supported because that can not be set via -G
        // option.
        if (pinp->modVarp()) {
            bool supported = false;
            if (const AstConst* const constp = VN_CAST(pinp->exprp(), Const)) {
                supported = true;
                if (constp->num().isString()
                    && !V3HierBlock::stringParamPassable(constp->num().toString())) {
                    pinp->v3warn(E_UNSUPPORTED, "Unsupported: String value of hierarchical block"
                                                " parameter with newline, double quote, '/*',"
                                                " or whitespace before '//'");
                }
            }
            if (!supported) {
                pinp->v3error(
                    AstNode::prettyNameQ(modp->origName())
                    << " has hier_block metacomment, hierarchical Verilation"
                    << " supports only integer/floating point/string and type param parameters");
            }
        } else if (const AstParamTypeDType* const typep = pinp->modPTypep()) {
            // Libraries are found by comparing values only
            pinp->v3warn(E_UNSUPPORTED, "Unsupported: Setting type parameter "
                                            << typep->prettyNameQ() << " of hierarchical block "
                                            << AstNode::prettyNameQ(modp->origName()));
        }
    }
    // Key in m_modNameMap of flavor 'name' of 'srcModp'. Same-named classes of different packages
    // have different flavors, while the clones of a recursive module share the flavors of a
    // module.
    static std::pair<const AstNodeModule*, string> modFlavorKey(const AstNodeModule* srcModp,
                                                                const string& name) {
        return {VN_IS(srcModp, Class) ? srcModp : nullptr, name};
    }
    // Whether 'modp' is the clone that elaborates the default parameters of 'srcModp'
    bool isDefaultClone(const AstNodeModule* modp, const AstNodeModule* srcModp) const {
        const auto it = m_modNameMap.find(modFlavorKey(srcModp, srcModp->name()));
        return it != m_modNameMap.end() && it->second.m_modp == modp;
    }
    bool moduleExists(const AstNodeModule* srcModp, const string& modName) const {
        if (m_allModuleNames.find(modName) != m_allModuleNames.end()) return true;
        if (m_modNameMap.find(modFlavorKey(srcModp, modName)) != m_modNameMap.end()) return true;
        return false;
    }

    string parameterizedHierBlockName(AstNodeModule* modp, AstPin* paramPinsp) {
        // Create a unique name in the following steps
        //  - Make a long name that includes all parameters, that appear
        //    in the alphabetical order.
        //  - Hash the long name to get valid Verilog symbol
        UASSERT_OBJ(modp->hierBlock(), modp, "should be used for hierarchical block");

        std::map<string, AstNode*> pins;

        for (AstPin* const pinp : VNList<AstPin>{paramPinsp}) {
            if (!pinp->exprp()) continue;  // An empty override keeps the default
            checkSupportedParam(modp, pinp);
            if (const AstVar* const varp = pinp->modVarp()) {
                if (varp->isGParam()) pins.emplace(varp->name(), pinp->exprp());
            } else if (VN_IS(pinp->exprp(), BasicDType) || VN_IS(pinp->exprp(), NodeDType)) {
                pins.emplace(pinp->name(), pinp->exprp());
            }
        }

        const auto pair = m_defaultParameterValues.emplace(
            std::piecewise_construct, std::forward_as_tuple(modp), std::forward_as_tuple());
        if (pair.second) {  // Not cached yet, so check parameters
            // A separately compiled library cannot receive defparams aimed into its body
            if (const AstPin* const defparamp = nestedDefparamp(modp)) {
                defparamp->v3warn(E_UNSUPPORTED, "Unsupported: defparam inside hierarchical block "
                                                     << AstNode::prettyNameQ(modp->origName()));
            }
            // Using map with key=string so that we can scan it in deterministic order
            DefaultValueMap params;
            for (AstNode* const stmtp : modp->stmtspList()) {
                if (AstVar* const varp = VN_CAST(stmtp, Var)) {
                    if (varp->isGParam()) {
                        AstConst* const constp = VN_CAST(varp->valuep(), Const);
                        // constp can be nullptr if the parameter is not used to instantiate sub
                        // module. varp->valuep() is not constified yet in the case.
                        // nullptr means that the parameter is using some default value.
                        params.emplace(varp->name(), constp);
                    }
                } else if (AstParamTypeDType* const p = VN_CAST(stmtp, ParamTypeDType)) {
                    AstNode* const dtypep = static_cast<AstNode*>(p->skipRefp());
                    params.emplace(p->name(), dtypep);
                }
            }
            pair.first->second = std::move(params);
        }
        const auto paramsIt = pair.first;
        if (paramsIt->second.empty()) return modp->origName();  // modp has no parameter

        string longname = modp->origName();
        for (auto&& defaultValue : paramsIt->second) {
            const auto pinIt = pins.find(defaultValue.first);
            // If the pin does not have a value assigned, use the default one.
            const AstNode* const nodep = pinIt == pins.end() ? defaultValue.second : pinIt->second;
            // This longname is not valid as verilog symbol, but ok, because it will be hashed
            longname += "_" + defaultValue.first + "=";
            // constp can be nullptr

            if (const AstConst* const p = VN_CAST(nodep, Const)) {
                // Treat modules parameterized with the same values but with different type as the
                // same.
                longname += p->num().ascii(false);
            } else if (nodep) {
                std::stringstream type;
                V3EmitV::verilogForTree(nodep, type);
                longname += type.str();
            }
        }
        UINFO(9, "       module params longname: " << longname);

        const auto iter = m_longMap.find(longname);
        if (iter != m_longMap.end()) return iter->second;  // Already calculated

        VHashSha512 hash;
        // Calculate hash using longname
        // The hash is used as the module suffix to find a module name that is unique in the design
        hash.insert(longname);
        while (true) {
            // Copy VHashSha512 just in case of hash collision
            VHashSha512 hashStrGen = hash;
            // Hex string must be a safe suffix for any symbol
            const string hashStr = hashStrGen.digestHex();
            for (string::size_type i = 1; i < hashStr.size(); ++i) {
                string newName = modp->origName();
                // Don't use '__' not to be encoded when this module is loaded later by Verilator
                if (newName.at(newName.size() - 1) != '_') newName += '_';
                newName += hashStr.substr(0, i);
                if (!moduleExists(modp, newName)) {
                    m_longMap.emplace(longname, newName);
                    return newName;
                }
            }
            // Hash collision. maybe just v3error is practically enough
            hash.insert(V3Os::trueRandom(64));
        }
    }
    void replaceRefsRecurse(AstNode* const nodep, const AstClass* const oldClassp,
                            AstClass* const newClassp) {
        // Self references linked in the first pass of V3LinkDot.cpp should point to the default
        // instance.
        if (AstClassRefDType* const classRefp = VN_CAST(nodep, ClassRefDType)) {
            if (classRefp->classp() == oldClassp) classRefp->classp(newClassp);
        } else if (AstClassOrPackageRef* const classRefp = VN_CAST(nodep, ClassOrPackageRef)) {
            if (classRefp->classOrPackageSkipp() == oldClassp)
                classRefp->classOrPackagep(newClassp);
        } else if (AstTypedef* const typedefp = VN_CAST(nodep, Typedef)) {
            // Update typedefs that refer to the old class to point to the new class
            if (typedefp->subDTypep()) {
                if (AstClassRefDType* const classRefp
                    = VN_CAST(typedefp->subDTypep(), ClassRefDType)) {
                    if (classRefp->classp() == oldClassp) { classRefp->classp(newClassp); }
                }
            }
        } else if (AstNodeFTaskRef* const ftaskRefp = VN_CAST(nodep, NodeFTaskRef)) {
            // Also update FuncRef/TaskRef packagep to point to new class
            // This fixes static method calls through typedefs in parameterized classes
            if (ftaskRefp->classOrPackagep() == oldClassp) ftaskRefp->classOrPackagep(newClassp);
            // Also update taskp if it points to a function in the old class.
            // AstNodeFTask::classOrPackagep() (op1) holds a parse-time
            // Dot/ClassOrPackageRef for extern declarations, which is deleted
            // in LinkDot::moveExternFuncDecl before V3Param runs. For inline
            // class methods op1 is nullptr. So this should never match.
            if (AstNodeFTask* const oldTaskp = ftaskRefp->taskp()) {
                if (oldTaskp->classOrPackagep() == oldClassp) {
                    oldTaskp->v3fatalSrc(  // LCOV_EXCL_LINE
                        "FTask classOrPackagep unexpectedly matches old class "
                        << oldClassp->prettyNameQ());
                }
            }
        }

        if (nodep->op1p()) replaceRefsRecurse(nodep->op1p(), oldClassp, newClassp);
        if (nodep->op2p()) replaceRefsRecurse(nodep->op2p(), oldClassp, newClassp);
        if (nodep->op3p()) replaceRefsRecurse(nodep->op3p(), oldClassp, newClassp);
        if (nodep->op4p()) replaceRefsRecurse(nodep->op4p(), oldClassp, newClassp);
        if (nodep->nextp()) replaceRefsRecurse(nodep->nextp(), oldClassp, newClassp);
    }

    // Helper visitor to update VarXRefs to use variables from specialized interfaces.
    // When a module with interface ports is cloned and the port's interface is remapped
    // to a specialized version, VarXRefs that access members of the old interface need
    // to be updated to reference the corresponding members in the new interface.
    class VarXRefRelinkVisitor final : public VNVisitor {
        AstNodeModule* m_modp;  // The cloned module we're updating
        std::unordered_map<AstVar*, AstNodeModule*> m_varModuleMap;  // Cache var->module lookups

    public:
        explicit VarXRefRelinkVisitor(AstNodeModule* newModp)
            : m_modp{newModp} {
            iterate(newModp);
        }

    private:
        // Find which module a variable belongs to, using cache to avoid repeated backp() walks
        AstNodeModule* findVarModule(AstVar* varp) {
            const auto it = m_varModuleMap.find(varp);
            if (it != m_varModuleMap.end()) return it->second;
            AstNodeModule* varModp = nullptr;
            for (AstNode* np = varp; np; np = np->backp()) {
                if (AstNodeModule* const modp = VN_CAST(np, NodeModule)) {
                    varModp = modp;
                    break;
                }
            }
            m_varModuleMap[varp] = varModp;
            return varModp;
        }

        void visit(AstVarXRef* nodep) override {
            AstVar* const varp = nodep->varp();
            if (!varp) {
                iterateChildren(nodep);
                return;
            }

            // Get the dotted prefix (port name) from the VarXRef
            // dotted() format: "portname" or "portname.subpath" or empty
            const string& dotted = nodep->dotted();
            if (dotted.empty()) {
                iterateChildren(nodep);
                return;
            }

            const size_t dotPos = dotted.find('.');
            // Interface array ports are dotted as "name__BRA__..__KET__"; strip to the
            // declared name.
            const string portName = AstNode::nameNoArray(
                (dotPos == string::npos) ? dotted : dotted.substr(0, dotPos));
            if (portName.empty()) {
                iterateChildren(nodep);
                return;
            }

            // Find the interface port variable in the cloned module
            AstVar* portVarp = nullptr;
            for (AstNode* const stmtp : m_modp->stmtspList()) {
                if (AstVar* const varChkp = VN_CAST(stmtp, Var)) {
                    if (varChkp->name() == portName && varChkp->isIfaceRef()) {
                        portVarp = varChkp;
                        break;
                    }
                }
            }
            if (!portVarp) {
                iterateChildren(nodep);
                return;
            }

            // Get the interface module from the port's dtype
            AstIfaceRefDType* const irefp
                = VN_CAST(arraySubDTypeDeepp(portVarp->subDTypep()), IfaceRefDType);
            if (!irefp) {
                iterateChildren(nodep);
                return;
            }

            AstNodeModule* const newIfacep = irefp->ifaceViaCellp();
            if (!newIfacep) {
                iterateChildren(nodep);
                return;
            }

            // Find which module the variable currently belongs to (cached)
            AstNodeModule* const varModp = findVarModule(varp);

            // If variable is in a different module than the port's interface, remap it
            if (varModp && varModp != newIfacep) {
                for (AstNode* const stmtp : newIfacep->stmtspList()) {
                    if (AstVar* const newVarp = VN_CAST(stmtp, Var)) {
                        if (newVarp->name() == varp->name()) {
                            UINFO(9, "VarXRef relink " << varp->name() << " in " << varModp->name()
                                                       << " -> " << newIfacep->name());
                            nodep->varp(newVarp);
                            break;
                        }
                    }
                }
            }
            iterateChildren(nodep);
        }
        void visit(AstNode* nodep) override { iterateChildren(nodep); }
    };

    // Retarget the captured references in newModp to its specialized interfaces.
    void fixupCrossModuleRefDTypes(AstNodeModule* newModp) {
        if (!V3LinkDotIfaceCapture::enabled()) return;
        UINFO(9, "iface capture clone fixup: " << newModp->prettyNameQ());
        int fixedCount = 0;
        // References in a class nested in newModp (e.g. a covergroup) are included.
        newModp->foreach([&](AstRefDType* refp) {
            const VIfaceCaptureTag* const tagp = V3LinkDotIfaceCapture::captureTag(refp);
            if (!tagp) return;

            AstNodeModule* const correctModp
                = V3LinkDotIfaceCapture::followCellPath(newModp, tagp->m_cellPath);
            UINFO(9, "  path fixup: " << refp << " cellPath='" << tagp->m_cellPath << "' -> "
                                      << (correctModp ? correctModp->name() : "<null>"));
            if (!correctModp || correctModp->dead()) return;
            if (correctModp->parameterizedTemplate()) return;

            bool fixed = false;
            if (refp->typedefp()) {
                if (AstTypedef* const newTdp = V3LinkDotIfaceCapture::findTypedefInModule(
                        correctModp, refp->typedefp()->name())) {
                    refp->typedefp(newTdp);
                    if (newTdp->subDTypep()) refp->refDTypep(newTdp->subDTypep());
                    fixed = true;
                }
            }
            if (!fixed && refp->refDTypep()) {
                if (AstNodeDType* const newDtp = V3LinkDotIfaceCapture::findDTypeInModule(
                        correctModp, refp->refDTypep()->name(), refp->refDTypep()->type())) {
                    refp->refDTypep(newDtp);
                    fixed = true;
                }
            }
            if (fixed) ++fixedCount;
        });
        V3Stats::addStatSum("IfaceCapture, Ledger fixups in V3Param", fixedCount);
    }

    class PinRelinkVisitor final : public VNVisitor {
        const AstNodeModule* const m_rootp;  // module being cloned

        void visit(AstCell* nodep) override {
            UINFO(9, "PinRelinkVisitor::visit " << nodep);
            // Don't relink Pins of the AstCell as:
            // 1. It's not possible to define module inside another module-like node, so the
            //   situation this Visitor is fixing cannot occur
            // 2. Recursive modules are handled elsewhere.
            //
            // Although, those pins may internally have pins that need relinking,
            // so we `iterateChildren`
            iterateChildren(nodep);
        }

        void relinkPins(const AstNode* const parentp, VNList<AstPin> list,
                        bool relinkRoot = false) {
            if (parentp && (relinkRoot || parentp != m_rootp) && parentp->clonep()) {
                for (AstPin* const pinp : list) {
                    UINFO(9, "[PinRelinkVisitor] Relinking: " << pinp);
                    pinp->cloneRelinkGen();
                }
            }
        }

        void visit(AstClassRefDType* refp) override {
            UINFO(9, "PinRelinkVisitor::visit " << refp << " parent=" << refp->classp());
            relinkPins(refp->classp(), refp->paramspList());
            iterateChildren(refp);
        }

        void visit(AstIfaceRefDType* refp) override {
            UINFO(9, "PinRelinkVisitor::visit " << refp << " parent=" << refp->ifacep());
            relinkPins(refp->ifacep(), refp->paramspList(), true);
            iterateChildren(refp);
        }

        void visit(AstClassOrPackageRef* refp) override {
            UINFO(9,
                  "PinRelinkVisitor::visit " << refp << " parent=" << refp->classOrPackageNodep());
            relinkPins(refp->classOrPackageNodep(), refp->paramspList());
            iterateChildren(refp);
        }

        void visit(AstRefDType* refp) override {
            UINFO(9, "PinRelinkVisitor::visit " << refp);
            relinkPins(refp->classOrPackagep(), refp->paramspList());
            iterateChildren(refp);
        }

        void visit(AstConfigUse* nodep) override {  // LCOV_EXCL_START
            // For now this is impossible (as config with params is unsupported, but developer that
            // will implement them, should stop here and think about this edge case
            UINFO(9, "PinRelinkVisitor::visit " << nodep);
            UASSERT_OBJ(!nodep->paramsp(), nodep,
                        "Parametrized ConfigUse should be rejected by parser");
        }  // LCOV_EXCL_STOP

        void visit(AstNode* nodep) override { iterateChildren(nodep); }

        explicit PinRelinkVisitor(AstNodeModule* modp)
            : m_rootp{modp} {
            UINFO(9, "PinRelinkVisitor::apply root=" << modp);
            iterate(modp);
        }

    public:
        static void apply(AstNodeModule* modp) { PinRelinkVisitor{modp}; }
    };

    // Return the clone elaborating this request, creating it if needed; nullptr on error
    const ModInfo* moduleFindOrClone(AstNodeModule* srcModp, AstNode* ifErrorp, AstPin* paramsp,
                                     const std::string& longname, const IfaceRefRefs& ifaceRefRefs,
                                     bool useDefaults) {
        // A default request is keyed by the definition's name; it still gets a clone.
        const std::string newname = useDefaults            ? srcModp->name()
                                    : srcModp->hierBlock() ? longname
                                                           : moduleCalcName(srcModp, longname);
        const auto it = m_modNameMap.find(modFlavorKey(srcModp, newname));
        if (it != m_modNameMap.end()) return &it->second;
        // Deep clone of new module
        // Note all module internal variables will be re-linked to the new modules by clone
        // However links outside the module (like on the upper cells) will not.
        AstNodeModule* const newModp = srcModp->cloneTree(false);
        V3Stats::addStatSum("Param, Specializations cloned", 1);
        // AstPin normally retains links to external module formals across cloning. For a cloned
        // module nodes, relink parameter pins whose formals were cloned with that module node
        // while clonep() is still valid, so nested parameterized classes link to original
        // module node's parameter formals.
        PinRelinkVisitor::apply(newModp);

        // Cloned from a template, which also suppresses width errors on it in widthParamsEdit.
        srcModp->parameterizedTemplate(true);
        // The clone is a specialized instance, not a template, so clear the flag it
        // inherited from srcModp
        newModp->parameterizedTemplate(false);

        newModp->name(newname);
        newModp->user2(false);  // We need to re-recurse this module once changed
        newModp->recursive(false);
        newModp->recursiveClone(false);
        newModp->hasGParam(false);
        // Recursion may need level cleanups
        if (!useDefaults && newModp->level() <= m_modp->level()) {
            newModp->level(m_modp->level() + 1);
        }
        if ((newModp->level() - srcModp->level()) >= (v3Global.opt.moduleRecursionDepth() - 2)) {
            ifErrorp->v3error("Exceeded maximum --module-recursion-depth of "
                              << v3Global.opt.moduleRecursionDepth());
            VL_DO_DANGLING(newModp->deleteTree(), newModp);
            return nullptr;
        }

        if (AstClass* const newClassp = VN_CAST(newModp, Class)) {
            replaceRefsRecurse(newModp->stmtsp(), newClassp, VN_AS(srcModp, Class));
        }

        // Keep tree sorted by level. Note: Different parameterizations of the same recursive
        // module end up with the same level, which we will need to fix up at the end, as we do not
        // know up front how recursive modules are expanded, and a later expansion might re-use an
        // earlier expansion (see t_recursive_module_bug_2).
        AstNode* insertp = srcModp;
        while (!useDefaults && VN_IS(insertp->nextp(), NodeModule)
               && VN_AS(insertp->nextp(), NodeModule)->level() <= newModp->level()) {
            insertp = insertp->nextp();
        }
        insertp->addNextHere(newModp);

        const auto iter
            = m_modNameMap.emplace(modFlavorKey(srcModp, newname), ModInfo{newModp}).first;
        CloneMap* const clonemapp = &(iter->second.m_cloneMap);
        UINFO(4, "     De-parameterize to new: " << newModp);

        // Grab all I/O so we can remap our pins later
        // Note we allow multiple users of a parameterized model,
        // thus we need to stash this info.
        collectPins(clonemapp, newModp);
        // Check if any parameter pins reference variables outside the cloned interface.
        // This is O(n) but acceptable since parameter pin lists are typically small (<10 pins).
        bool needRelinkByName = false;
        if (paramsp) {
            for (AstPin* const pinp : VNList<AstPin>{paramsp}) {
                if (pinp->modVarp() && clonemapp->find(pinp->modVarp()) == clonemapp->end()) {
                    needRelinkByName = true;
                    break;
                }
            }
        }
        if (needRelinkByName) {
            relinkPinsByName(paramsp, newModp);
        } else {
            relinkPins(clonemapp, paramsp);
        }

        // Fix any interface references
        for (auto it = ifaceRefRefs.cbegin(); it != ifaceRefRefs.cend(); ++it) {
            const AstIfaceRefDType* const portIrefp = it->first;
            const AstIfaceRefDType* const pinIrefp = it->second;
            AstIfaceRefDType* const cloneIrefp = portIrefp->clonep();
            UINFO(8, "     IfaceOld " << portIrefp);
            UINFO(8, "     IfaceTo  " << pinIrefp);
            UASSERT_OBJ(cloneIrefp, portIrefp, "parameter clone didn't hit AstIfaceRefDType");
            UINFO(8, "     IfaceClo " << cloneIrefp);
            cloneIrefp->ifacep(pinIrefp->ifaceViaCellp());
            // The connection now selects the specialization, so the port's parameters are done.
            if (AstPin* const pinsp = cloneIrefp->paramsp()) {
                VL_DO_DANGLING(m_deleter.pushDeletep(pinsp->unlinkFrBackWithNext()), pinsp);
            }
            UINFO(8, "     IfaceNew " << cloneIrefp);
        }

        // Fix VarXRefs that reference variables in old interfaces.
        // Now that interface port dtypes have been updated above, we can use them
        // to find the correct interface for each VarXRef.
        if (!ifaceRefRefs.empty()) { VarXRefRelinkVisitor{newModp}; }

        // Fix cross-module REFDTYPE pointers in newModp.
        UASSERT_OBJ(newModp, srcModp, "newModp null before hierarchy fixup");
        fixupCrossModuleRefDTypes(newModp);

        // Assign parameters to the constants specified
        // DOES clone() so must be finished with module clonep() before here
        for (AstPin* const pinp : VNList<AstPin>{paramsp}) {
            if (pinp->exprp()) {
                if (AstVar* const modvarp = pinp->modVarp()) {
                    AstNode* const newp = pinp->exprp();  // Const or ConsArray
                    AstConst* const exprp = VN_CAST(newp, Const);
                    AstConst* const origp = VN_CAST(modvarp->valuep(), Const);
                    const bool overridden
                        = !(origp && exprp && ParameterizedHierBlocks::areSame(exprp, origp));
                    // Remove any existing parameter
                    if (modvarp->valuep()) modvarp->valuep()->unlinkFrBack()->deleteTree();
                    // Set this parameter to value requested by cell
                    UINFO(9, "       set param " << modvarp << " = " << newp);
                    modvarp->valuep(newp->cloneTree(false));
                    modvarp->overriddenParam(overridden);
                } else if (AstParamTypeDType* const modptp = pinp->modPTypep()) {
                    AstNodeDType* const dtypep = VN_AS(pinp->exprp(), NodeDType);
                    UASSERT_OBJ(dtypep, pinp, "unlinked param dtype");
                    if (modptp->childDTypep()) modptp->childDTypep()->unlinkFrBack()->deleteTree();
                    // Set this parameter to value requested by cell
                    modptp->childDTypep(dtypep->cloneTree(false));
                    // Later V3LinkDot will convert the ParamDType to a Typedef
                    // Not done here as may be localparams, etc, that also need conversion
                }
            }
        }

        return &iter->second;
    }
    // Return the clone elaborating the default parameters of 'srcModp'
    AstNodeModule* defaultClone(AstNodeModule* srcModp) {
        const ModInfo* const infop = moduleFindOrClone(srcModp, srcModp, nullptr, "", {}, true);
        UASSERT_OBJ(infop, srcModp, "A default clone does not add a recursion level");
        return infop->m_modp;
    }

    void convertToStringp(AstNode* nodep) {
        // Should be called on values of parameters of type string to convert them
        // to properly typed string constants.
        // Has no effect if the value is not a string constant.
        AstConst* const constp = VN_CAST(nodep, Const);
        // Check if it wasn't already converted
        if (constp && !constp->num().isString()) {
            constp->replaceWith(
                new AstConst{constp->fileline(), AstConst::String{}, constp->num().toString()});
            VL_DO_DANGLING(constp->deleteTree(), constp);
        }
    }

    // Fold a param/lparam member's value to a Const in place.  Resolves any
    // class::member Dots in the value first (including those buried behind
    // VarRefs to sibling lparams that are not yet const, e.g. `one = base`
    // where `base = inner_a::v`), resolving siblings deepest-first so the
    // whole chain constifies.  `inProgress` guards against reference cycles.
    void constifyMemberValue(AstVar* varp, std::set<AstVar*>& inProgress) {
        if (!varp->valuep() || VN_IS(varp->valuep(), Const)) return;
        if (!inProgress.insert(varp).second) {
            // Re-entered while still resolving varp: its value transitively
            // references itself.  Report and replace the value with a Const, as
            // otherwise the unresolved Dot reaches V3Width as an untyped node.
            varp->v3error("Variable's initial value is circular: " << varp->prettyNameQ());
            varp->valuep()->unlinkFrBack()->deleteTree();
            varp->valuep(new AstConst{varp->fileline(), AstConst::Signed32{}, 0});
            return;
        }
        // First resolve sibling lparams this value references, so their Dots
        // are folded before we inline them here.
        std::set<AstVar*> siblings;
        varp->valuep()->foreach([&](const AstVarRef* refp) {
            AstVar* const refVarp = refp->varp();
            if (refVarp && refVarp->isParam() && refVarp->valuep()
                && !VN_IS(refVarp->valuep(), Const)) {
                siblings.insert(refVarp);
            }
        });
        for (AstVar* const sibp : siblings) constifyMemberValue(sibp, inProgress);
        // Resolve class-scoped references and any member selections they expose.
        resolveDeferredDotsReachableFrom(varp->valuep(), m_modp);
        V3Const::constifyParamsEdit(varp);
        cleanTwoStateParamValue(varp);
        inProgress.erase(varp);
    }

    // Return the member name on a deferred Dot RHS, including a selected member.
    static AstParseRef* memberParseRef(AstNode* nodep) {
        if (AstParseRef* const refp = VN_CAST(nodep, ParseRef)) return refp;
        AstNodePreSel* const selp = VN_CAST(nodep, NodePreSel);
        return selp ? VN_CAST(selp->fromp(), ParseRef) : nullptr;
    }

    // Replace a deferred Dot with valuep, preserving any select on the member name.
    static void replaceMemberDot(AstDot* dotp, AstParseRef* memberRefp, AstNodeExpr* valuep) {
        if (memberRefp == dotp->rhsp()) {
            dotp->replaceWith(valuep);
        } else {
            memberRefp->replaceWith(valuep);
            VL_DO_DANGLING(memberRefp->deleteTree(), memberRefp);
            dotp->replaceWith(dotp->rhsp()->unlinkFrBack());
        }
        VL_DO_DANGLING(dotp->deleteTree(), dotp);
    }

    // True for an expression produced while lowering a deferred struct-member chain.
    static bool isDeferredMemberBase(const AstNodeExpr* nodep) {
        if (VN_IS(nodep, MemberRef)) return true;
        if (const AstNodePreSel* const selp = VN_CAST(nodep, NodePreSel)) {
            const AstNodeDType* const fromDTypep = selp->fromp()->dtypep();
            const AstNodeArrayDType* const arrayDTypep
                = fromDTypep ? VN_CAST(fromDTypep->skipRefOrNullp(), NodeArrayDType) : nullptr;
            if (arrayDTypep) {
                const AstNodeDType* const elemDTypep = arrayDTypep->subDTypep();
                return elemDTypep && VN_IS(elemDTypep->skipRefOrNullp(), NodeUOrStructDType);
            }
            return isDeferredMemberBase(selp->fromp());
        }
        const AstNodeDType* const dtypep = nodep->dtypep();
        return dtypep && VN_IS(dtypep->skipRefOrNullp(), NodeUOrStructDType);
    }

    // Lower a Dot exposed after its inner class::member reference was substituted.
    static void resolveMemberDot(AstDot* dotp) {
        AstNodeExpr* const lhsp = VN_CAST(dotp->lhsp(), NodeExpr);
        AstParseRef* const memberRefp = memberParseRef(dotp->rhsp());
        if (!lhsp || !memberRefp || !isDeferredMemberBase(lhsp)) return;
        AstMemberRef* const newp = new AstMemberRef{memberRefp->fileline(), lhsp->unlinkFrBack(),
                                                    VFlagChildDType{}, memberRefp->name()};
        replaceMemberDot(dotp, memberRefp, newp);
    }

    // Link refp to memberp, if a type, declared in memberClassp
    static void linkClassType(AstRefDType* refp, AstNode* memberp, AstClass* memberClassp) {
        if (AstParamTypeDType* const typep = VN_CAST(memberp, ParamTypeDType)) {
            refp->refDTypep(typep);
            refp->classOrPackagep(memberClassp);
        } else if (AstTypedef* const typedefp = VN_CAST(memberp, Typedef)) {
            refp->typedefp(typedefp);
        }
    }

    // Helper to resolve DOT to RefDType for class type references.
    // If the class is parameterized and not yet specialized, specialize it first.
    // This handles cases like: iface #(param_class#(value)::typedef_name)
    void resolveDotToTypedef(AstNode* exprp) {
        AstDot* const dotp = VN_CAST(exprp, Dot);
        if (!dotp) return;
        UINFO(9, "Resolve deferred Dot: " << dotp);
        AstClassOrPackageRef* const classRefp = VN_CAST(dotp->lhsp(), ClassOrPackageRef);
        if (!classRefp) {
            resolveMemberDot(dotp);
            return;
        }
        AstParseRef* const parseRefp = memberParseRef(dotp->rhsp());
        if (!parseRefp) return;

        AstClass* lhsClassp = VN_CAST(classRefp->classOrPackageSkipp(), Class);

        // Specialize parameterized class through type parameter indirection (#7000)
        AstParamTypeDType* const paramTypep
            = VN_CAST(classRefp->classOrPackageNodep(), ParamTypeDType);
        if (paramTypep) {
            AstNodeDType* const dtypep = paramTypep->subDTypep();
            AstClassRefDType* const classRefDTypep
                = dtypep ? VN_CAST(dtypep->skipRefOrNullp(), ClassRefDType) : nullptr;
            if (classRefDTypep) {
                AstClass* const srcClassp = classRefDTypep->classp();
                if (srcClassp && srcClassp->hasGParam() && classRefDTypep->paramsp()) {
                    if (lhsClassp == srcClassp || !lhsClassp) {
                        classRefDeparam(classRefDTypep, srcClassp);
                        lhsClassp = classRefDTypep->classp();
                    }
                }
            }
        }

        if (classRefp->paramsp()) {
            AstClass* const srcClassp = VN_CAST(classRefp->classOrPackageNodep(), Class);
            if (srcClassp && srcClassp->hasGParam()) {
                if (lhsClassp == srcClassp || !lhsClassp) {
                    classRefDeparam(classRefp, srcClassp);
                    lhsClassp = VN_CAST(classRefp->classOrPackageSkipp(), Class);
                }
            }
        }
        // Typedef-aliased paramed class (e.g., typedef C#(7) my_c; my_c::b).
        if (AstClassRefDType* const crp = classRefDTypeOfNode(classRefp->classOrPackageNodep())) {
            if (AstClass* const srcClassp = crp->classp()) {
                if (srcClassp->hasGParam() && crp->paramsp()) {
                    classRefDeparam(crp, srcClassp);
                    if (AstClass* const newClassp = crp->classp()) lhsClassp = newClassp;
                }
            }
        }
        if (!lhsClassp) return;

        AstClass* memberClassp = nullptr;
        AstNode* const memberp
            = findClassMember(lhsClassp, parseRefp->name(), memberClassp /*ref*/);
        UINFO(9, "Resolve deferred class member: " << parseRefp->name() << " -> " << memberp);
        if (VN_IS(memberp, ParamTypeDType) || VN_IS(memberp, Typedef)) {
            if (parseRefp != dotp->rhsp()) return;
            AstRefDType* const refp = new AstRefDType{dotp->fileline(), parseRefp->name()};
            linkClassType(refp, memberp, memberClassp);
            dotp->replaceWith(refp);
            VL_DO_DANGLING(dotp->deleteTree(), dotp);
        } else if (AstVar* const varp = VN_CAST(memberp, Var)) {
            substituteParamMember(dotp, parseRefp, varp);
        }
    }

    // Substitute a class param/lparam member's constant value for dotp. The
    // reverse-order deferred-Dot walk lowers any outer fields to MemberRefs.
    void substituteParamMember(AstDot* const dotp, AstParseRef* const memberRefp,
                               AstVar* const varp) {
        if (!varp->isParam() || !varp->valuep()) return;
        if (!VN_IS(varp->valuep(), Const)) {
            std::set<AstVar*> inProgress;
            constifyMemberValue(varp, inProgress);
        }
        AstConst* const constp = VN_CAST(varp->valuep(), Const);
        if (!constp) return;
        AstConst* const newp = constp->cloneTree(false);
        newp->dtypep(varp->subDTypep());
        replaceMemberDot(dotp, memberRefp, newp);
    }

    // Resolve one class-scoped RefDType. The generic deferred walk finds these
    // through every dtype wrapper and follows out-of-tree typedef references.
    void resolveParamClassRefDType(AstRefDType* refp) {
        if (refp->typedefp() || refp->refDTypep()) return;

        AstClassOrPackageRef* const classRefp
            = VN_CAST(refp->classOrPackageOpp(), ClassOrPackageRef);
        if (!classRefp) return;

        AstClass* srcClassp = VN_CAST(classRefp->classOrPackageNodep(), Class);
        if (srcClassp && srcClassp->hasGParam()) {
            classRefDeparam(classRefp, srcClassp);
            return;
        }

        // Follow typedef chain to find the underlying ClassRefDType
        AstNode* targetp = classRefp->classOrPackageNodep();
        while (const AstTypedef* const tdefp = VN_CAST(targetp, Typedef))
            targetp = tdefp->subDTypep();
        if (AstNodeDType* const dtargetp = VN_CAST(targetp, NodeDType))
            targetp = dtargetp->skipRefOrNullp();
        if (!targetp) return;
        AstClassRefDType* const classRefDTypep = VN_CAST(targetp, ClassRefDType);
        if (!classRefDTypep) return;
        srcClassp = classRefDTypep->classp();
        if (!srcClassp) return;

        AstClass* newClassp = srcClassp;
        if (srcClassp->hasGParam()) {
            classRefDeparam(classRefDTypep, srcClassp);
            newClassp = classRefDTypep->classp();
        }
        linkClassMemberType(refp, newClassp);
    }

    // Link refp to the type it names in classp or a class it extends
    void linkClassMemberType(AstRefDType* refp, AstClass* classp) {
        AstClass* memberClassp = nullptr;
        AstNode* const memberp = findClassMember(classp, refp->name(), memberClassp /*ref*/);
        linkClassType(refp, memberp, memberClassp);
        if (refp->typedefp()) refp->classOrPackagep(memberClassp);
    }

    // True if a $bits/$size type query in nodep's parameters reads another type parameter.
    static bool defaultParamsHaveTypeQueryOnParamType(const AstClassRefDType* nodep) {
        bool found = false;
        nodep->foreach([&](const AstAttrOf* attrp) {
            if (found || !attrp->attrType().isTypeQuery()) return;
            const AstRefDType* const refp = VN_CAST(attrp->fromp(), RefDType);
            if (refp && VN_IS(refp->refDTypep(), ParamTypeDType)) found = true;
        });
        return found;
    }

    // Check if exprp's class matches origp's class after deparameterization.
    // Handles both the simple case (user4p link to the default clone) and the
    // nested case where the default's inner class has non-default sub-parameters
    // (e.g., uvm_sequence#(uvm_reg_item) where uvm_reg_item != default uvm_sequence_item).
    bool classTypeMatchesDefaultClone(const AstNodeDType* exprp, const AstNodeDType* origp) {
        exprp = exprp->skipRefp();
        origp = origp->skipRefp();
        const auto* const exprClassRefp = VN_CAST(exprp, ClassRefDType);
        const auto* const origClassRefp = VN_CAST(origp, ClassRefDType);
        if (!exprClassRefp || !origClassRefp) return false;
        // Fast path: the template's default clone
        const AstNodeModule* const defaultClonep
            = VN_CAST(origClassRefp->classp()->user4p(), Class);
        if (defaultClonep && defaultClonep == exprClassRefp->classp()) return true;
        // Skip the comparison when the default's $bits/$size reads another type parameter, as
        // deparameterizing it below would resolve that shared type at the wrong width (#7711).
        if (defaultParamsHaveTypeQueryOnParamType(origClassRefp)) return false;
        // Slow path: deparameterize the default type and compare the result.
        // Different templates can never match; use origName() because exprp's
        // class may already be a specialization (clone) of the template.
        if (!origClassRefp->classp()->hasGParam()) return false;
        if (origClassRefp->classp()->origName() != exprClassRefp->classp()->origName())
            return false;
        // Prevent re-entry when classRefDeparam recurses through cellPinCleanup.
        if (!m_defaultCloneInProgress.insert(origClassRefp->classp()).second) return false;
        // const_cast safe: cloneTree doesn't modify the source
        AstClassRefDType* const origClonep = static_cast<AstClassRefDType*>(
            const_cast<AstClassRefDType*>(origClassRefp)->cloneTree(false));
        AstNodeModule* const resolvedModp = classRefDeparam(origClonep, origClassRefp->classp());
        const bool match = resolvedModp && VN_CAST(resolvedModp, Class) == exprClassRefp->classp();
        VL_DO_DANGLING(origClonep->deleteTree(), origClonep);
        m_defaultCloneInProgress.erase(origClassRefp->classp());
        return match;
    }

    static bool paramConstsEqualAtMaxWidth(AstConst* exprp, AstConst* origp) {
        // Return true if two integer constants are equal after sign-extending
        // both to max(width).  A typed parameter default (e.g. byte) is
        // narrower than a 32-bit pin expression, so sameTree/areSame fail.
        if (exprp->num().width() == origp->num().width()) return false;
        if (exprp->num().isOpaque()) return false;
        if (origp->num().isOpaque()) return false;
        const int maxWidth = std::max(exprp->num().width(), origp->num().width());
        V3Number exprNum{exprp, maxWidth};
        if (exprp->num().isSigned()) {
            exprNum.opExtendS(exprp->num(), exprp->num().width());
        } else {
            exprNum.opAssign(exprp->num());
        }
        V3Number origNum{origp, maxWidth};
        if (origp->num().isSigned()) {
            origNum.opExtendS(origp->num(), origp->num().width());
        } else {
            origNum.opAssign(origp->num());
        }
        return exprNum.isCaseEq(origNum);
    }

    // Rewrite placeholder __VGIfaceParam pins emitted by
    // LinkDotResolveVisitor::addImplicitParametersOfGenericIface for a nested
    // generic-interface forwarding chain (#7454). Must run here (not in
    // V3LinkDot's Param/Resolve visitor at LDS_PARAMED) because:
    //   * linkDotParamed runs AFTER V3Param, at which point cellDeparam has
    //     already consumed the pin via moduleFindOrClone (variant naming off
    //     pinp->exprp()'s IfaceRefDType) and genericInterfaceVarSetup (hard
    //     VN_AS cast to IfaceRefDType); and
    //   * the enclosing module's port only becomes a concrete IfaceRefDType
    //     after its own nodeDeparam has specialized it. That specialization
    //     happens in V3Param's top-down walk, so the window between "outer
    //     port resolved" and "inner cellDeparam starts" exists only here.
    void resolveGenericIfaceForwardingPins(AstPin* paramsp) {
        for (AstPin* const pinp : VNList<AstPin>{paramsp}) {
            if (!pinp->exprp()) continue;
            if (!VString::startsWith(pinp->name(), "__VGIfaceParam")) continue;
            const AstNodeVarRef* const fwdRefp = VN_CAST(pinp->exprp(), NodeVarRef);
            if (!fwdRefp) continue;
            const AstIfaceRefDType* const resolvedp
                = VN_CAST(fwdRefp->varp()->childDTypep()->skipRefp(), IfaceRefDType);
            UASSERT_OBJ(resolvedp, pinp,
                        "Generic interface forwarding pin not specialized before use");
            AstIfaceRefDType* const newIrefp = new AstIfaceRefDType{
                resolvedp->fileline(), resolvedp->modportFileline(), resolvedp->cellName(),
                resolvedp->ifaceName(), resolvedp->modportName()};
            newIrefp->ifacep(resolvedp->ifacep());
            if (resolvedp->paramsp()) {
                newIrefp->addParamsp(resolvedp->paramsp()->cloneTree(true));
            }
            pinp->exprp()->unlinkFrBack()->deleteTree();
            pinp->exprp(newIrefp);
        }
    }

    // Include the pin's value in the specialization name, so cells passing equal
    // values share one module clone.
    void nameByPinValue(AstPin* pinp, AstNodeModule* srcModp, AstVar* modvarp, string& longnamer,
                        bool& any_overridesr) {
        longnamer += "_" + paramSmallName(srcModp, modvarp) + paramValueNumber(pinp->exprp());
        any_overridesr = true;
    }

    // Return a parameter value widthed to the parameter's type and with other parameters
    // substituted, so equal values are named alike; null if not yet computable.
    AstConst* normedParamValue(AstVar* modvarp, AstNode* valuep, AstPin* paramsp,
                               AstNodeModule* srcModp) {
        AstConst* normedp = nullptr;
        AstVar* cloneVarp = modvarp->cloneTree(false);
        bool cloneVarpUnresolved = false;
        if (AstNode* const oldValuep = cloneVarp->valuep()) {
            oldValuep->unlinkFrBack();
            VL_DO_DANGLING(oldValuep->deleteTree(), oldValuep);
        }
        cloneVarp->valuep(valuep->cloneTree(false));
        if (AstNodeDType* const origDTypep = modvarp->subDTypep()) {
            // Attach clone under cloneVarp so the root has a back pointer.
            if (cloneVarp->childDTypep()) cloneVarp->childDTypep()->unlinkFrBack()->deleteTree();
            cloneVarp->childDTypep(origDTypep->cloneTree(false));
            cloneVarp->dtypep(nullptr);
            // Inline param refs so widthing doesn't touch the template (#7411).
            constexpr int maxSubstIters = 1000;
            for (int it = 0; it < maxSubstIters; ++it) {
                bool any = false;
                cloneVarp->foreach([&](AstVarRef* varrefp) {
                    AstVar* const targetp = varrefp->varp();
                    AstNode* replacep = nullptr;
                    for (AstPin* const pp : VNList<AstPin>{paramsp}) {
                        if (pp->modVarp() == targetp) {
                            // A pattern or array override names the value too
                            if (VN_IS(pp->exprp(), Const) || VN_IS(pp->exprp(), Pattern)
                                || VN_IS(pp->exprp(), ConsArray)) {
                                replacep = pp->exprp()->cloneTree(false);
                            }
                            break;
                        }
                    }
                    if (!replacep && targetp->valuep()) {
                        replacep = targetp->valuep()->cloneTree(false);
                    }
                    // An inlined pattern takes the type of its parameter
                    AstPattern* const patp = VN_CAST(replacep, Pattern);
                    if (patp && !patp->childDTypep() && targetp->childDTypep()) {
                        patp->childDTypep(targetp->childDTypep()->cloneTree(false));
                    }
                    if (replacep) {
                        varrefp->replaceWith(replacep);
                        VL_DO_DANGLING(varrefp->deleteTree(), varrefp);
                        any = true;
                    }
                });
                // Replace RefDType to a ParamTypeDType with pin override
                // or the paramtype's default so constify below does not
                // reach into the template.  Collect then replace in
                // reverse so descendants aren't freed early.
                std::vector<std::pair<AstRefDType*, AstNodeDType*>> toReplace;
                cloneVarp->foreach([&](AstRefDType* refp) {
                    AstParamTypeDType* const ptdp = VN_CAST(refp->refDTypep(), ParamTypeDType);
                    if (!ptdp) return;
                    AstPin* overridePinp = nullptr;
                    for (AstPin* const pp : VNList<AstPin>{paramsp}) {
                        if (pp->modPTypep() == ptdp) {
                            overridePinp = pp;
                            break;
                        }
                    }
                    AstNodeDType* const substp = overridePinp
                                                     ? VN_CAST(overridePinp->exprp(), NodeDType)
                                                     : ptdp->subDTypep();
                    if (substp) toReplace.emplace_back(refp, substp);
                });
                for (auto it = toReplace.rbegin(); it != toReplace.rend(); ++it) {
                    AstRefDType* const refp = it->first;
                    refp->replaceWith(it->second->cloneTree(false));
                    VL_DO_DANGLING(refp->deleteTree(), refp);
                    any = true;
                }
                if (!any) break;
            }
            // Skip the widthing constify if anything left can't be evaluated here: a
            // reference, as to a variable or around a cycle, an unresolved type
            // parameter, or a type or enum item of the template
            cloneVarp->foreach([&](AstNode* np) {
                if (VN_IS(np, VarRef)) {
                    cloneVarpUnresolved = true;
                    return;
                }
                if (AstEnumItemRef* const itemRefp = VN_CAST(np, EnumItemRef)) {
                    if (V3LinkDotIfaceCapture::findOwnerModule(itemRefp->itemp()) == srcModp) {
                        cloneVarpUnresolved = true;
                    }
                    return;
                }
                AstRefDType* const refp = VN_CAST(np, RefDType);
                if (!refp) return;
                if (VN_IS(refp->refDTypep(), ParamTypeDType)) {
                    UINFO(5, "  cellPinCleanup: skip normedNamep "
                             "(unresolved RefDType->ParamTypeDType) param="
                                 << modvarp->prettyNameQ());
                    cloneVarpUnresolved = true;
                }
                // A type declared in the template must not be widthed there
                if (V3LinkDotIfaceCapture::findOwnerModule(refp->typedefp()) == srcModp
                    || V3LinkDotIfaceCapture::findOwnerModule(refp->refDTypep()) == srcModp) {
                    cloneVarpUnresolved = true;
                }
            });
        }
        if (!cloneVarpUnresolved) {
            V3Const::constifyParamsEdit(cloneVarp);
            cleanTwoStateParamValue(cloneVarp);
            if (AstConst* const widthedp = VN_CAST(cloneVarp->valuep(), Const)) {
                // Stamp the port's type so equal values hash the same.
                if (cloneVarp->dtypep()) widthedp->dtypep(cloneVarp->dtypep());
                // The name text takes the signedness from the number, so match the type
                widthedp->num().isSigned(widthedp->isSigned());
                widthedp->unlinkFrBack();
                normedp = widthedp;
            }
        }
        VL_DO_DANGLING(cloneVarp->deleteTree(), cloneVarp);
        return normedp;
    }

    bool sameScalarDefault(AstConst* exprp, AstVar* varp) {
        AstNode* const valuep = varp->valuep();
        if (!valuep) return false;
        AstVar* holderp = nullptr;
        AstConst* origp = VN_CAST(valuep, Const);
        if (!origp) {
            if (!VN_IS(valuep, Cast) && !VN_IS(valuep, CastSize)) return false;
            if (valuep->exists(
                    [](AstNode* np) { return VN_IS(np, VarRef) || VN_IS(np, RefDType); }))
                return false;
            // Fold only the copied expression; its declaration may depend on other parameters.
            holderp = varp->cloneTree(false);
            V3Const::constifyParamsEdit(holderp->valuep());
            origp = VN_CAST(holderp->valuep(), Const);
        }
        bool same = false;
        if (origp && exprp->num().isString() && !origp->num().isString()
            && isString(varp->subDTypep())) {
            same = exprp->num().toString() == origp->num().toString();
        } else if (origp && varp->untypedParam()) {
            // The value gives the parameter its width, and unless 'signed' its signedness
            // (IEEE 1800-2023 6.20.2), so normalize the default as the pin. A constant of a
            // rangeless type needs no other parameters.
            AstConst* const normedOrigp = origp->num().isOpaque()
                                              ? nullptr
                                              : normedParamValue(varp, origp, nullptr, nullptr);
            AstConst* const comparep = normedOrigp ? normedOrigp : origp;
            same = exprp->sameValueType(comparep) && exprp->sameTree(comparep);
            if (normedOrigp) VL_DO_DANGLING(normedOrigp->deleteTree(), normedOrigp);
        } else if (origp) {
            same = exprp->sameTree(origp)
                   || (exprp->num().width() == origp->num().width()
                       && ParameterizedHierBlocks::areSame(exprp, origp))
                   || paramConstsEqualAtMaxWidth(exprp, origp);
        }
        if (holderp) VL_DO_DANGLING(holderp->deleteTree(), holderp);
        return same;
    }

    // Name the specialization by a value pin, or prepare a type pin, noting in
    // overridingTypePinsr whether it differs from the default
    void cellPinCleanup(AstNode* nodep, AstPin* pinp, AstPin* paramsp, AstNodeModule* srcModp,
                        string& longnamer, bool& any_overridesr,
                        std::unordered_set<const AstPin*>& overridingTypePinsr) {
        if (!pinp->exprp()) return;  // No-connect
        if (AstVar* const modvarp = pinp->modVarp()) {
            resolveDeferredDotsReachableFrom(modvarp->subDTypep(), m_modp);
            if (!modvarp->isGParam()) {
                pinp->v3fatalSrc("Attempted parameter setting of non-parameter: Param "
                                 << pinp->prettyNameQ() << " of " << nodep->prettyNameQ());
            } else if (VN_IS(pinp->exprp(), Pattern)
                       || (VN_IS(pinp->exprp(), ConsArray)
                           && arraySubDTypep(modvarp->subDTypep()))) {
                nameByPinValue(pinp, srcModp, modvarp, longnamer, any_overridesr);
            } else {
                UINFO(9, "cellPinCleanup: before constify " << pinp << " " << modvarp);
                V3Const::constifyParamsEdit(pinp->exprp());
                if (VN_IS(pinp->exprp(), NodeCons)) {
                    nameByPinValue(pinp, srcModp, modvarp, longnamer, any_overridesr);
                    return;
                }
                UINFO(9, "cellPinCleanup: after constify " << pinp);
                // String constants are parsed as logic arrays and converted to strings in V3Const.
                // At this moment, some constants may have been already converted.
                // To correctly compare constants, both should be of the same type,
                // so they need to be converted.
                if (isString(modvarp->subDTypep())) convertToStringp(pinp->exprp());
                AstConst* const exprp = VN_CAST(pinp->exprp(), Const);
                // Width the pin to the port's type so equal values hash the same (#5479).
                AstConst* normedNamep = nullptr;
                if (exprp && !exprp->num().isDouble() && !exprp->num().isString()) {
                    normedNamep = normedParamValue(modvarp, exprp, paramsp, srcModp);
                }
                AstConst* const namingExprp = normedNamep ? normedNamep : exprp;
                if (!exprp) {
                    // With DepGraph architecture, all expressions should be constants
                    // by the time V3Param runs. If not, it's an error.
                    UINFO(9, "cellPinCleanup: NOT CONST after constify " << pinp);
                    UINFOTREE(1, pinp, "", "errnode");
                    pinp->v3error("Can't convert defparam value to constant: Param "
                                  << pinp->prettyNameQ() << " of " << nodep->prettyNameQ());
                    AstNode* const pinExprp = pinp->exprp();
                    pinExprp->replaceWith(new AstConst{pinp->fileline(), AstConst::WidthedValue{},
                                                       modvarp->width(), 0});
                    VL_DO_DANGLING(pinExprp->deleteTree(), pinExprp);
                } else if (sameScalarDefault(modvarp->untypedParam() ? namingExprp : exprp,
                                             modvarp)) {
                    // Setting parameter to its default value.  Just ignore it.
                    // This prevents making additional modules, and makes coverage more
                    // obvious as it won't show up under a unique module page name.
                    UINFO(9, "cellPinCleanup: same as default " << pinp);
                } else if (namingExprp->num().isDouble() || namingExprp->num().isString()
                           || namingExprp->num().isFourState()
                           || namingExprp->num().width() != 32
                           // A plain name omits the signedness an untyped parameter takes
                           || (modvarp->untypedParam() && !namingExprp->isSigned())) {
                    longnamer += ("_" + paramSmallName(srcModp, modvarp)
                                  + paramValueNumber(namingExprp));
                    any_overridesr = true;
                } else {
                    longnamer += ("_" + paramSmallName(srcModp, modvarp)
                                  + namingExprp->num().ascii(false));
                    any_overridesr = true;
                }
                if (normedNamep) VL_DO_DANGLING(normedNamep->deleteTree(), normedNamep);
            }
        } else if (AstParamTypeDType* const modvarp = pinp->modPTypep()) {
            // Resolve the pin and declared type through arbitrary dtype wrappers
            // and typedef chains before widthing either one.
            resolveDeferredDotsReachableFrom(pinp->exprp(), m_modp);
            resolveDeferredDotsReachableFrom(modvarp->subDTypep(), m_modp);

            AstNodeDType* rawTypep = VN_CAST(pinp->exprp(), NodeDType);
            // Guard against widthing a struct/union still owned by a
            // parameterized template interface (not yet specialized).
            // widthParamsEdit is destructive: it evaluates range expressions,
            // sets didWidth=1, and removes Range nodes, which would corrupt
            // the template's BASICDTYPEs for all subsequent clones.
            // Triggered by deeply nested parameterized interfaces (e.g.
            // outer_if containing inner_if with struct typedefs) when the
            // inner interface hasn't been specialized yet.
            bool skipWidthForTemplateStruct = false;
            {
                // Use non-asserting skip: before widthParamsEdit, type(expr)
                // constructs may contain unlinked REFDTYPEs (e.g. type(x-y))
                AstNodeDType* const resolvedp = rawTypep ? rawTypep->skipRefOrNullp() : nullptr;
                if (resolvedp && (VN_IS(resolvedp, StructDType) || VN_IS(resolvedp, UnionDType))) {
                    AstNodeModule* const ownerModp
                        = V3LinkDotIfaceCapture::findOwnerModule(resolvedp);
                    // Skip if owned by a parameterized interface
                    if (ownerModp && VN_IS(ownerModp, Iface) && ownerModp->hasGParam()) {
                        skipWidthForTemplateStruct = true;
                        V3Stats::addStatSum("Param, Template struct width skips", 1);
                        UINFO(9, "SKIP-WIDTH-TEMPLATE: struct="
                                     << resolvedp->prettyTypeNameQ() << " templateOwner="
                                     << ownerModp->prettyNameQ() << " pin=" << pinp->prettyNameQ()
                                     << " of " << nodep->prettyNameQ()
                                     << " srcMod=" << srcModp->prettyNameQ());
                    }
                }
                if (rawTypep && !skipWidthForTemplateStruct) V3Width::widthParamsEdit(rawTypep);
            }
            // A name left unlinked, e.g. one inherited through a circular base, is not a type
            AstNodeDType* exprp
                = rawTypep && rawTypep->skipRefOrNullp() ? rawTypep->skipRefToNonRefp() : nullptr;
            const AstNodeDType* origp = modvarp->skipRefToNonRefp();
            if (!exprp) {
                pinp->v3error("Parameter type pin value isn't a type: Param "
                              << modvarp->prettyNameQ() << " of " << nodep->prettyNameQ());
                // Continue with the declared type, as specialization expects a type
                AstNode* const oldp = pinp->exprp();
                oldp->replaceWith(modvarp->subDTypep()->cloneTree(false));
                VL_DO_DANGLING(m_deleter.pushDeletep(oldp), oldp);
            } else if (!origp) {
                pinp->v3error("Parameter type variable isn't a type: Param "
                              << modvarp->prettyNameQ());
            } else {
                UINFO(9, "Parameter type assignment expr=" << exprp << " to " << origp);
                if (!skipWidthForTemplateStruct) {
                    V3Const::constifyParamsEdit(pinp->exprp());  // Reconcile typedefs
                    // Constify may have caused pinp->exprp to change
                    rawTypep = VN_AS(pinp->exprp(), NodeDType);
                    exprp = rawTypep->skipRefToNonRefp();
                }
                if (!modvarp->fwdType().isNodeCompatible(exprp)) {
                    pinp->v3error("Parameter type expression type "
                                  << exprp->prettyDTypeNameQ()
                                  << " violates parameter's forwarding type '"
                                  << modvarp->fwdType().ascii() << "'");
                }
                if (exprp->similarDType(origp) || classTypeMatchesDefaultClone(exprp, origp)) {
                    // Setting parameter to its default value.  Just ignore it.
                    // This prevents making additional modules, and makes coverage more
                    // obvious as it won't show up under a unique module page name.
                } else {
                    if (!skipWidthForTemplateStruct) {
                        VL_DO_DANGLING(V3Const::constifyParamsEdit(exprp), exprp);
                        rawTypep = VN_CAST(pinp->exprp(), NodeDType);
                        exprp = rawTypep ? rawTypep->skipRefToNonRefp() : nullptr;
                    }
                    // Deparameterize ClassRefDType before name generation (#7000)
                    if (AstClassRefDType* const classRefDTypep = VN_CAST(exprp, ClassRefDType)) {
                        if (classRefDTypep->paramsp() && classRefDTypep->classp()
                            && classRefDTypep->classp()->hasGParam()) {
                            classRefDeparam(classRefDTypep, classRefDTypep->classp());
                        }
                    }
                    overridingTypePinsr.emplace(pinp);  // Named once every pin is prepared
                }
            }
        } else {
            pinp->v3fatalSrc("Parameter not found in sub-module: Param "
                             << pinp->prettyNameQ() << " of " << nodep->prettyNameQ());
        }
    }

    // Elaborated generate block of the given name among the items, in an implied block or not
    static AstGenBlock* findGenBlock(AstNode* itemsp, const string& name) {
        for (AstNode* itemp = itemsp; itemp; itemp = itemp->nextp()) {
            if (AstGenBlock* const blockp = VN_CAST(itemp, GenBlock)) {
                if (blockp->implied()) {
                    if (AstGenBlock* const foundp = findGenBlock(blockp->itemsp(), name)) {
                        return foundp;
                    }
                } else if (blockp->name() == name) {
                    return blockp;
                }
            }
        }
        return nullptr;
    }
    // Link a pin through a generate block to the interface in the elaborated block
    // Returns false if not found, which V3LinkDot reports when it relinks the pin
    bool relinkGenBlockPin(AstNode* exprp) {
        AstVarXRef* const xrefp = unlinkedGenBlockPinRef(exprp);
        if (!xrefp) return true;
        AstNode* itemsp = m_modp->stmtsp();
        string remaining = xrefp->dotted();
        while (!remaining.empty()) {
            const size_t dotPos = remaining.find('.');
            const AstGenBlock* const blockp = findGenBlock(itemsp, remaining.substr(0, dotPos));
            if (!blockp) return false;
            itemsp = blockp->itemsp();
            remaining = dotPos == string::npos ? "" : remaining.substr(dotPos + 1);
        }
        for (AstNode* itemp = itemsp; itemp; itemp = itemp->nextp()) {
            AstVar* const varp = VN_CAST(itemp, Var);
            if (varp && varp->name() == xrefp->name()) xrefp->varp(varp);
        }
        return xrefp->varp();
    }
    void cellInterfaceCleanup(AstPin* pinsp, AstNodeModule* srcModp, string& longnamer,
                              bool& any_overridesr, IfaceRefRefs& ifaceRefRefs) {
        for (AstPin* const pinp : VNList<AstPin>{pinsp}) {
            const AstVar* const modvarp = pinp->modVarp();
            if (modvarp && VN_IS(arraySubDTypeDeepp(modvarp->subDTypep()), IfaceGenericDType)) {
                continue;
            }
            if (modvarp->isIfaceRef()) {
                // arraySubDTypeDeepp returns input unchanged if not an array.
                AstIfaceRefDType* const portIrefp
                    = VN_CAST(arraySubDTypeDeepp(modvarp->subDTypep()), IfaceRefDType);
                const AstNode* const exprp = pinp->exprp();
                if (VN_IS(exprp, CellArrayRef)) {
                    // CellArrayRef not yet linked; V3LinkDot resolves this pin later.
                    UINFO(9, "Skipping interface cleanup for CellArrayRef pin: " << pinp);
                    continue;
                }
                if (!relinkGenBlockPin(pinp->exprp())) continue;
                AstIfaceRefDType* pinIrefp = nullptr;
                // Pin is a VarRef to a var of (possibly arrayed) iface type.
                if (const AstNodeVarRef* const vrp = VN_CAST(exprp, NodeVarRef)) {
                    if (vrp->varp()) {
                        pinIrefp
                            = VN_CAST(arraySubDTypeDeepp(vrp->varp()->subDTypep()), IfaceRefDType);
                    }
                }
                // Pin is a select, of any depth, of a VarRef (e.g. SelBit/ArraySel into an iface
                // array, or a slice of a row of a multi-dimensional one)
                if (!pinIrefp && exprp) {
                    const AstNode* basep = exprp;
                    while (const AstNodePreSel* const selp = VN_CAST(basep, NodePreSel)) {
                        basep = selp->fromp();
                    }
                    if (const AstNodeVarRef* const vrp = VN_CAST(basep, NodeVarRef)) {
                        const AstVar* selectedVarp = vrp->varp();
                        if (const AstVarXRef* const xrefp = VN_CAST(vrp, VarXRef)) {
                            // Resolve through the actual parent interface specialization.
                            AstNodeModule* const ownerp
                                = V3LinkDotIfaceCapture::followCellPath(m_modp, xrefp->dotted());
                            if (const AstIface* const ifacep = VN_CAST(ownerp, Iface)) {
                                if (const AstVar* const varp
                                    = VN_CAST(m_memberMap.findMember(ifacep, vrp->name()), Var)) {
                                    selectedVarp = varp;
                                }
                            }
                        }
                        if (selectedVarp) {
                            pinIrefp = VN_CAST(arraySubDTypeDeepp(selectedVarp->subDTypep()),
                                               IfaceRefDType);
                        }
                    }
                }

                UINFO(9, "     portIfaceRef " << portIrefp);

                if (!portIrefp) {
                    pinp->v3error("Interface port " << modvarp->prettyNameQ()
                                                    << " is not an interface " << modvarp);
                } else if (!pinIrefp) {
                    pinp->v3error("Interface port "
                                  << modvarp->prettyNameQ()
                                  << " is not connected to interface/modport pin expression");
                } else {
                    UINFO(9, "     pinIfaceRef " << pinIrefp);
                    if (portIrefp->ifaceViaCellp() != pinIrefp->ifaceViaCellp()) {
                        UINFO(9, "     IfaceRefDType needs reconnect  " << pinIrefp);
                        // A pin connected to the interface's default clone does not change
                        // the module's specialization
                        if (!isDefaultClone(pinIrefp->ifaceViaCellp(),
                                            portIrefp->ifaceViaCellp())) {
                            longnamer += ("_" + paramSmallName(srcModp, pinp->modVarp())
                                          + paramValueNumber(pinIrefp));
                            any_overridesr = true;
                        }
                        ifaceRefRefs.emplace_back(portIrefp, pinIrefp);
                        if (portIrefp->ifacep() != pinIrefp->ifacep()
                            // Might be different only due to param cloning, so check names too
                            && portIrefp->ifaceName() != pinIrefp->ifaceName()) {
                            pinp->v3error("Port " << pinp->prettyNameQ() << " expects "
                                                  << AstNode::prettyNameQ(portIrefp->ifaceName())
                                                  << " interface but pin connects "
                                                  << AstNode::prettyNameQ(pinIrefp->ifaceName())
                                                  << " interface");
                        }
                    }
                }
            }
        }
    }

    // Set interfaces types inside generic modules
    // to the corresponding values of implicit parameters
    void genericInterfaceVarSetup(const AstPin* const paramsp, const AstPin* const pinsp) {
        std::unordered_map<string, const AstPin*> paramspMap;
        for (const AstPin* pinp = paramsp; pinp; pinp = VN_AS(pinp->nextp(), Pin)) {
            if (VString::startsWith(pinp->name(), "__VGIfaceParam")) {
                paramspMap.insert({pinp->name().substr(std::strlen("__VGIfaceParam")), pinp});
            }
        }

        if (paramspMap.empty()) return;

        for (const AstNode* nodep = pinsp; nodep; nodep = nodep->nextp()) {
            if (const AstPin* const pinp = VN_CAST(nodep, Pin)) {
                if (AstVar* const varp = pinp->modVarp()) {
                    const auto iter = paramspMap.find(varp->name());
                    if (iter == paramspMap.end()) continue;
                    const AstPin* const paramp = iter->second;
                    paramspMap.erase(iter);
                    // A reused specialization's port was already set by its first use
                    AstNodeDType* dtypep = varp->childDTypep()->elemDTypep();
                    if (AstIfaceGenericDType* const ifaceGDTypep
                        = VN_CAST(dtypep, IfaceGenericDType)) {
                        AstNode* const backp = ifaceGDTypep->backp();
                        ifaceGDTypep->unlinkFrBack();
                        const AstIfaceRefDType* const ifacerefp
                            = VN_AS(paramp->exprp(), IfaceRefDType);
                        AstIfaceRefDType* const newIfacerefp = new AstIfaceRefDType{
                            ifaceGDTypep->fileline(), ifaceGDTypep->modportFileline(),
                            ifaceGDTypep->name(), ifacerefp->ifaceName(),
                            ifaceGDTypep->modportName()};
                        newIfacerefp->ifacep(ifacerefp->ifacep());
                        if (auto* const arrDtp = VN_CAST(backp, NodeArrayDType)) {
                            arrDtp->childDTypep(newIfacerefp);
                        } else if (auto* const arrDtp = VN_CAST(backp, BracketArrayDType)) {
                            arrDtp->childDTypep(newIfacerefp);
                        } else {
                            varp->childDTypep(newIfacerefp);
                        }
                        VL_DO_DANGLING(m_deleter.pushDeletep(ifaceGDTypep), ifaceGDTypep);
                    }
                    if (paramspMap.empty()) return;
                }
            }
        }

        UASSERT(paramspMap.empty(), "Not every generic interface implicit param is used");
    }

    void resolveDefaultParams(AstNode* nodep) {
        AstClassOrPackageRef* classOrPackageRefp = VN_CAST(nodep, ClassOrPackageRef);
        AstClassRefDType* classRefDTypep = VN_CAST(nodep, ClassRefDType);
        AstClass* classp = nullptr;
        AstPin* paramsp = nullptr;

        if (classOrPackageRefp) {
            classp = VN_CAST(classOrPackageRefp->classOrPackageSkipp(), Class);
            if (!classp) return;  // No parameters in packages
            paramsp = classOrPackageRefp->paramsp();
        } else if (classRefDTypep) {
            classp = classRefDTypep->classp();
            paramsp = classRefDTypep->paramsp();
        } else {
            nodep->v3fatalSrc("resolveDefaultParams called on node which is not a Class ref");
        }

        UASSERT_OBJ(classp, nodep, "Class or interface ref has no classp/ifacep");

        // Get the parameter list for this class
        m_classTypeParams.clear();
        m_paramIndex.clear();
        for (AstNode* const stmtp : classp->memberspList()) {
            if (AstParamTypeDType* paramTypep = VN_CAST(stmtp, ParamTypeDType)) {
                // Only consider formal class type parameters (generic parameters),
                // not localparam type declarations inside the class body.
                if (!paramTypep->isGParam()) continue;
                m_paramIndex.emplace(paramTypep, static_cast<int>(m_classTypeParams.size()));
                m_classTypeParams.emplace_back(paramTypep, -1);
            }
        }

        // For each parameter, detect either a dependent default (copy from previous param)
        // or a direct type default (for ex. int). Store dependency index in
        // m_classParams[i].second, default type in defaultTypeNodes[i].
        std::vector<AstNodeDType*> defaultTypeNodes(m_classTypeParams.size(), nullptr);
        for (size_t i = 0; i < m_classTypeParams.size(); ++i) {
            AstParamTypeDType* const paramTypep = m_classTypeParams[i].first;
            // Parser places defaults/constraints under childDTypep as AstRequireDType
            AstRequireDType* const reqDtp = VN_CAST(paramTypep->getChildDTypep(), RequireDType);
            if (!reqDtp) continue;

            // If default is a reference to another param type, record dependency
            if (AstRefDType* const refDtp = VN_CAST(reqDtp->subDTypep(), RefDType)) {
                if (AstParamTypeDType* const sourceParamp
                    = VN_CAST(refDtp->refDTypep(), ParamTypeDType)) {
                    auto it = m_paramIndex.find(sourceParamp);
                    if (it != m_paramIndex.end()) { m_classTypeParams[i].second = it->second; }
                    continue;  // dependency handled
                }
            }

            // If default is a direct type (for ex. int)
            // also record dependency
            if (AstNodeDType* const dtp = VN_CAST(reqDtp->lhsp(), NodeDType)) {
                defaultTypeNodes[i] = dtp;
            }
        }

        // Count existing pins and capture them by index for easy lookup
        // Type parameters when named can be given in any order, but later we depend
        // on the order when handling defaults. So here we reorder them
        // for proper handling. The remaining ones are just pushed back
        std::vector<AstPin*> pinsByIndex;
        pinsByIndex.resize(m_classTypeParams.size(), nullptr);
        for (AstPin* const pinp : VNList<AstPin>{paramsp}) {
            AstParamTypeDType* const typep = pinp->modPTypep();
            const auto it = typep ? m_paramIndex.find(typep) : m_paramIndex.end();
            if (it != m_paramIndex.end()) {
                pinsByIndex[it->second] = pinp;
            } else {
                pinsByIndex.push_back(pinp);
            }
        }

        // For each missing parameter, get its pin from dependency or direct default.
        // A dependent default can reference a parameter declared later (not IEEE, but
        // we support it here), so repeat until no further parameter can be resolved.
        for (bool resolvedSome = true; resolvedSome;) {
            resolvedSome = false;
            for (size_t paramIdx = 0; paramIdx < m_classTypeParams.size(); paramIdx++) {
                if (pinsByIndex[paramIdx]) continue;
                const int sourceParamIdx = m_classTypeParams[paramIdx].second;

                AstPin* newPinp = nullptr;

                // Case 1: Dependent default -> clone the source pin's type, but only once
                // the source parameter itself has been resolved (it might be listed later)
                if (sourceParamIdx >= 0 && pinsByIndex[sourceParamIdx]) {
                    newPinp = pinsByIndex[sourceParamIdx]->cloneTree(false);
                }

                // Case 2: Direct default type (e.g., int), create a new pin with that dtype
                if (!newPinp && defaultTypeNodes[paramIdx]) {
                    AstNodeDType* const dtypep = defaultTypeNodes[paramIdx];
                    newPinp = new AstPin{dtypep->fileline(), static_cast<int>(paramIdx) + 1,
                                         "__paramNumber" + cvtToStr(paramIdx + 1),
                                         dtypep->cloneTree(false)};
                }

                if (newPinp) {
                    newPinp->name("__paramNumber" + cvtToStr(paramIdx + 1));
                    newPinp->param(true);
                    newPinp->modPTypep(m_classTypeParams[paramIdx].first);
                    if (classOrPackageRefp) {
                        classOrPackageRefp->addParamsp(newPinp);
                    } else if (classRefDTypep) {
                        classRefDTypep->addParamsp(newPinp);
                    }
                    // Update local tracking so future dependent defaults can find it
                    pinsByIndex[paramIdx] = newPinp;
                    if (!paramsp) paramsp = newPinp;
                    resolvedSome = true;
                }
            }
        }
    }

    AstNodeModule* nodeDeparamCommon(AstNode* nodep, AstNodeModule* srcModp, AstPin* paramsp,
                                     AstPin* pinsp, bool any_overrides) {
        // Returns new or reused module
        paramsp = sortParamPins(srcModp, paramsp);
        // Make sure constification worked
        // Must be a separate loop, as constant conversion may have changed some pointers.
        string longname = srcModp->name() + "_";
        if (debug() >= 9 && paramsp) paramsp->dumpTreeAndNext(cout, "-  cellparams: ");

        if (srcModp->hierBlock()) {
            longname = parameterizedHierBlockName(srcModp, paramsp);
            any_overrides = longname != srcModp->name();
        } else {
            // Prepare every pin before naming any, as naming a value can depend on the others:
            // fold each value pin, as a class reference's may not be yet, and resolve each type
            std::unordered_set<const AstPin*> overridingTypePins;
            for (AstPin* const pinp : VNList<AstPin>{paramsp}) {
                if (!pinp->exprp()) continue;  // An empty override keeps the default
                if (pinp->modPTypep()) {
                    cellPinCleanup(nodep, pinp, paramsp, srcModp, longname /*ref*/,
                                   any_overrides /*ref*/, overridingTypePins /*ref*/);
                    continue;
                }
                AstVar* const modvarp = pinp->modVarp();
                if (!modvarp || !modvarp->isGParam()) continue;
                resolveDeferredDotsReachableFrom(modvarp->subDTypep(), m_modp);
                // An untyped pattern can't be folded without its parameter's type
                const AstPattern* const patternp = VN_CAST(pinp->exprp(), Pattern);
                if (patternp && !patternp->childDTypep()) continue;
                if (!VN_IS(pinp->exprp(), Const) && !VN_IS(pinp->exprp(), NodeCons)) {
                    // The pin, so a conditional of patterns is typed as an override's value
                    V3Const::constifyParamsEdit(pinp);
                }
            }
            for (AstPin* const pinp : VNList<AstPin>{paramsp}) {
                if (AstParamTypeDType* const modptp = pinp->modPTypep()) {
                    if (!overridingTypePins.count(pinp)) continue;
                    AstNodeDType* const typep = VN_AS(pinp->exprp(), NodeDType);
                    longname += "_" + paramSmallName(srcModp, modptp)
                                + paramValueNumber(typep->skipRefToNonRefp());
                    any_overrides = true;
                    continue;
                }
                cellPinCleanup(nodep, pinp, paramsp, srcModp, longname /*ref*/,
                               any_overrides /*ref*/, overridingTypePins /*ref*/);
            }
        }
        IfaceRefRefs ifaceRefRefs;
        cellInterfaceCleanup(pinsp, srcModp, longname /*ref*/, any_overrides /*ref*/,
                             ifaceRefRefs /*ref*/);

        if (VN_IS(nodep, Cell) && nestedDefparamp(srcModp)) {
            // Defparams may give each instance different values (see nodeDeparam)
            longname += "__Vdefparam" + V3Hash{srcModp->someInstanceName()}.toString();
            any_overrides = true;
        }
        if (VN_IS(nodep, Cell) && srcModp->hasUpwardRef()) {
            // Upward references may resolve differently from each enclosing generate block
            const string& instName = srcModp->someInstanceName();
            const string genPath = instName.substr(0, instName.rfind('.'));
            longname += "__Vup" + V3Hash{m_modp->name() + genPath}.toString();
            any_overrides = true;
        }
        if (VN_IS(nodep, Cell) && m_instanceClasses.inModule(srcModp)) {
            // The first instance keeps the name, so a module with one instance is not renamed
            if (const int count = m_instanceCounts[longname]++) {
                longname += "__Vinst" + std::to_string(count);
                any_overrides = true;
                V3Stats::addStatSum("Param, Module copies for classes", 1);
            }
        }

        UINFO(9,
              "nodeDeparamCommon: " << srcModp->prettyNameQ() << " overrides=" << any_overrides);

        AstNodeModule* newModp = nullptr;
        if (m_hierBlocks.hierSubRun() && m_hierBlocks.isHierBlock(srcModp->origName())) {
            AstNodeModule* const paramedModp
                = m_hierBlocks.findByParams(srcModp->origName(), paramsp, m_modp);
            if (!paramedModp) return nullptr;  // Unsupported, already reported
            // The library wrapper already represents the selected parameter values.
            newModp = defaultClone(paramedModp);
            relinkPinsByName(pinsp, newModp);
        } else if (!any_overrides && !elaboratesOnClones(srcModp)) {
            UINFO(9, "nodeDeparamCommon: no overrides, reusing " << srcModp);
            UINFO(8, "Cell parameters all match original values, skipping expansion.");
            newModp = srcModp;
        } else {
            // A class default clone takes its resolved default type pins explicitly.
            const bool applyPins = any_overrides || VN_IS(srcModp, Class);
            const ModInfo* const modInfop
                = moduleFindOrClone(srcModp, nodep, applyPins ? paramsp : nullptr, longname,
                                    ifaceRefRefs, !any_overrides);
            if (!modInfop) return nullptr;
            // We need to relink the pins to the new module
            relinkPinsByName(pinsp, modInfop->m_modp);
            UINFO(8, "     Done with " << modInfop->m_modp);
            newModp = modInfop->m_modp;
        }

        const bool cloned = (newModp != srcModp);
        UINFO(9, "nodeDeparamCommon result: " << newModp->prettyNameQ() << " cloned=" << cloned);

        // ParamVisitor skips the body of a class still marked hasGParam(), relying on it
        // being visited through a reference instead.  A class reached only by a deferred
        // class-scoped reference (e.g. the 'C#(V)::t' default of a type parameter that the
        // instantiation overrides) is never visited, so record specializations here.
        // user2() is set once processWorkQ has elaborated the body, which needs no re-queue.
        AstClass* const newClassp = VN_CAST(newModp, Class);
        if (newClassp && !newClassp->user2()) m_specializedClassps.push_back(newClassp);

        // Link a class template to its default clone for later relinking of references
        if (!any_overrides && VN_IS(srcModp, Class) && cloned) { srcModp->user4p(newModp); }

        for (AstNode* const stmtp : newModp->stmtspList()) {
            if (AstParamTypeDType* dtypep = VN_CAST(stmtp, ParamTypeDType)) {
                if (VN_IS(dtypep->skipRefOrNullp(), VoidDType)) {
                    nodep->v3error(
                        "Class parameter type without default value is never given value"
                        << " (IEEE 1800-2023 6.20.1): " << dtypep->prettyNameQ());
                }
            }
            if (AstVar* const varp = VN_CAST(stmtp, Var)) {
                if (VN_IS(newModp, Class) && varp->isParam() && !varp->valuep()) {
                    nodep->v3error("Class parameter without default value is never given value"
                                   << " (IEEE 1800-2023 6.20.1): " << varp->prettyNameQ());
                }
            }
        }

        genericInterfaceVarSetup(paramsp, pinsp);

        // Detach the parameters from the cell; they're not relevant any longer. Defer deletion
        // because m_cellps in ParamVisitor may still contain references below a parameter pin.
        if (paramsp) {
            VL_DO_DANGLING(m_deleter.pushDeletep(paramsp->unlinkFrBackWithNext()), paramsp);
        }
        return newModp;
    }

    AstNodeModule* cellDeparam(AstCell* nodep, AstNodeModule* srcModp) {
        // Must always clone __Vrcm (recursive modules)
        AstNodeModule* const newModp = nodeDeparamCommon(nodep, srcModp, nodep->paramsp(),
                                                         nodep->pinsp(), nodep->recursive());
        if (!newModp) return nullptr;
        nodep->modp(newModp);  // Might be unchanged if not cloned (newModp == srcModp)
        nodep->modName(newModp->name());
        nodep->recursive(false);
        return newModp;
    }
    AstNodeModule* ifaceRefDeparam(AstIfaceRefDType* const nodep, AstNodeModule* srcModp) {
        // Check for self-reference pattern: typedef iface#(T) this_type inside interface iface
        // When processing inside a specialized interface, the IfaceRefDType should point to
        // the owner interface, not create an intermediate specialization.
        if (m_modp && VN_IS(m_modp, Iface)) {
            AstIface* ownerIfacep = const_cast<AstIface*>(VN_AS(m_modp, Iface));
            const string ownerOrigName
                = ownerIfacep->origName().empty() ? ownerIfacep->name() : ownerIfacep->origName();
            const string srcOrigName
                = srcModp->origName().empty() ? srcModp->name() : srcModp->origName();
            string ownerBaseName = ownerOrigName;
            const size_t ownerPos = ownerBaseName.find("__");
            if (ownerPos != string::npos) ownerBaseName = ownerBaseName.substr(0, ownerPos);
            string srcBaseName = srcOrigName;
            const size_t srcPos = srcBaseName.find("__");
            if (srcPos != string::npos) srcBaseName = srcBaseName.substr(0, srcPos);

            if (ownerBaseName == srcBaseName) {
                bool allOwnParams = true;
                for (AstPin* pinp = nodep->paramsp(); pinp && allOwnParams;
                     pinp = VN_AS(pinp->nextp(), Pin)) {
                    if (AstRefDType* const refp = VN_CAST(pinp->exprp(), RefDType)) {
                        if (AstParamTypeDType* const ptdp
                            = VN_CAST(refp->refDTypep(), ParamTypeDType)) {
                            AstNodeModule* const ptdOwnerp
                                = V3LinkDotIfaceCapture::findOwnerModule(ptdp);
                            if (ptdOwnerp != m_modp) allOwnParams = false;
                        } else {
                            pinp->v3error(  // LCOV_EXCL_LINE
                                "Self-referencing interface typedef "
                                "parameter is not a type parameter of "
                                "the enclosing interface");
                        }
                    } else {
                        pinp->v3error(  // LCOV_EXCL_LINE
                            "Self-referencing interface typedef "
                            "parameter is not a type reference");
                    }
                }
                if (allOwnParams) {
                    UINFO(5, "ifaceRefDeparam: self-reference pattern detected in "
                                 << ownerIfacep->prettyNameQ() << ", using owner interface");
                    V3Stats::addStatSum("Param, Self-reference iface typedefs", 1);
                    nodep->ifacep(ownerIfacep);
                    if (nodep->paramsp()) nodep->paramsp()->unlinkFrBackWithNext()->deleteTree();
                    return ownerIfacep;
                }
            }
        }

        AstNodeModule* const newModp
            = nodeDeparamCommon(nodep, srcModp, nodep->paramsp(), nullptr, false);
        if (!newModp) return nullptr;
        nodep->ifacep(VN_AS(newModp, Iface));
        return newModp;
    }
    AstNodeModule* classRefDeparam(AstClassOrPackageRef* nodep, AstNodeModule* srcModp) {
        resolveDefaultParams(nodep);
        AstNodeModule* const newModp
            = nodeDeparamCommon(nodep, srcModp, nodep->paramsp(), nullptr, false);
        if (!newModp) return nullptr;
        nodep->classOrPackagep(newModp);  // Might be unchanged if not cloned (newModp == srcModp)

        // If this ClassOrPackageRef is a child of a RefDType (e.g., typedef class#(T)::member_t),
        // resolve the RefDType's typedef to point to the typedef inside the specialized class
        AstRefDType* const refDTypep = VN_CAST(nodep->backp(), RefDType);
        AstClass* const newClassp = refDTypep ? VN_CAST(newModp, Class) : nullptr;
        if (newClassp && !refDTypep->typedefp() && !refDTypep->subDTypep()) {
            linkClassMemberType(refDTypep, newClassp);
            UINFO(9, "Resolve parameterized class type: " << refDTypep);
        }
        return newModp;
    }
    AstNodeModule* classRefDeparam(AstClassRefDType* nodep, AstNodeModule* srcModp) {
        resolveDefaultParams(nodep);
        AstNodeModule* const newModp
            = nodeDeparamCommon(nodep, srcModp, nodep->paramsp(), nullptr, false);
        if (!newModp) return nullptr;
        AstClass* const newClassp = VN_AS(newModp, Class);
        nodep->classp(newClassp);  // Might be unchanged if not cloned (newModp == srcModp)
        nodep->classOrPackagep(newClassp);
        return newClassp;
    }

    // Resolve deferred class-scoped references in post-order. Resolution may
    // deparameterize a class and delete its parameter pins, so no pointer to a
    // child may remain pending when its parent is resolved.
    class DeferredResolverVisitor final : public VNVisitor {
        ParamProcessor& m_processor;  // Processor used to resolve deferred references
        std::set<const AstNode*> m_reachedDecls;
        AstNode* m_scopep;  // Root, or declaration reached from it, being iterated
        AstNodeModule* m_scopeModp = nullptr;  // Module declaring m_scopep, once needed
        bool m_inPin = false;  // Under a parameter override, which may use inherited names
        bool m_inDecl = false;  // Under a declaration reached through a reference
        bool m_inDot = false;  // Under a dotted name, resolved by its own scope

        bool firstReach(const AstNode* const declp) { return m_reachedDecls.insert(declp).second; }

        void iterateDecl(AstNode* declp, AstNode* subp) {
            VL_RESTORER(m_scopep);
            VL_RESTORER(m_scopeModp);
            VL_RESTORER(m_inDecl);
            m_scopep = declp;
            m_scopeModp = nullptr;
            m_inDecl = true;
            iterate(subp);
        }
        void iterateParamType(AstParamTypeDType* const paramTypep) {
            if (firstReach(paramTypep)) iterateDecl(paramTypep, paramTypep);
        }
        void iterateTypedef(AstTypedef* const tdefp) {
            if (firstReach(tdefp)) iterateDecl(tdefp, tdefp->subDTypep());
        }
        // Class whose inherited members an unlinked name here may refer to, if any
        AstClass* inheritingClassp() {
            if (!m_inPin || m_inDot) return nullptr;
            if (!m_scopeModp) m_scopeModp = V3LinkDotIfaceCapture::findOwnerModule(m_scopep);
            AstClass* const classp = VN_CAST(m_scopeModp, Class);
            // Only resolve in specializations, as each is copied from its template
            if (!classp || classp->hasGParam()) return nullptr;
            return classp;
        }

        void visit(AstNode* nodep) override { iterateChildren(nodep); }
        void visit(AstPin* nodep) override {
            VL_RESTORER(m_inPin);
            VL_RESTORER(m_inDecl);
            VL_RESTORER(m_inDot);
            m_inPin = nodep->param();
            m_inDecl = false;  // Specialization consumes the override
            m_inDot = false;
            iterateChildren(nodep);
        }
        void visit(AstParseRef* nodep) override {
            iterateChildren(nodep);
            AstClass* const classp = inheritingClassp();
            if (!classp) return;
            // The member's declaration may itself use inherited names
            if (AstNode* const newp = m_processor.resolveInheritedParseRef(nodep, classp)) {
                iterate(newp);
            }
        }
        void visit(AstClassOrPackageRef* nodep) override {
            iterateChildren(nodep);
            AstNode* const targetp = nodep->classOrPackageNodep();
            if (AstTypedef* const tdefp = VN_CAST(targetp, Typedef)) {
                iterateTypedef(tdefp);
            } else if (AstParamTypeDType* const paramTypep = VN_CAST(targetp, ParamTypeDType)) {
                iterateParamType(paramTypep);
            }
        }
        void visit(AstDot* nodep) override {
            {
                VL_RESTORER(m_inDot);
                m_inDot = true;
                iterateChildren(nodep);
            }
            m_processor.resolveDotToTypedef(nodep);
        }
        void visit(AstRefDType* nodep) override {
            iterateChildren(nodep);
            if (AstClass* const classp = inheritingClassp()) {
                m_processor.resolveInheritedRefDType(nodep, classp, m_inDecl);
            }
            AstTypedef* const tdefp = nodep->typedefp();
            if (tdefp) {
                iterateTypedef(tdefp);
            } else if (AstParamTypeDType* const paramTypep
                       = VN_CAST(nodep->refDTypep(), ParamTypeDType)) {
                iterateParamType(paramTypep);
            }
            m_processor.resolveParamClassRefDType(nodep);
        }
        void visit(AstVarRef* nodep) override {
            iterateChildren(nodep);
            AstVar* const varp = nodep->varp();
            if (firstReach(varp)) {
                iterateDecl(varp, varp->subDTypep());
                const auto& deferredVarps = v3Global.rootp()->deferredParamVarps();
                if (varp->varType() == VVarType::LPARAM && deferredVarps.count(varp)) {
                    UASSERT_OBJ(varp->valuep(), varp, "VarRef should have non-null valuep");
                    iterateDecl(varp, varp->valuep());
                }
            }
        }

    public:
        DeferredResolverVisitor(ParamProcessor& processor, AstNode* rootp)
            : m_processor{processor}
            , m_scopep{rootp} {
            iterate(rootp);
        }
    };

    // Link a name in a parameter override of classp to a member classp inherits. Returns the
    // replacement reference, if any.
    AstNode* resolveInheritedParseRef(AstParseRef* nodep, AstClass* classp) {
        AstClass* memberClassp = nullptr;
        AstNode* const memberp = findClassMember(classp, nodep->name(), memberClassp /*ref*/);
        AstNode* newp = nullptr;
        if (VN_IS(memberp, ParamTypeDType) || VN_IS(memberp, Typedef)) {
            AstRefDType* const refp = new AstRefDType{nodep->fileline(), nodep->name()};
            linkClassType(refp, memberp, memberClassp);
            newp = refp;
        } else if (AstVar* const varp = VN_CAST(memberp, Var)) {
            newp = new AstVarRef{nodep->fileline(), varp, VAccess::READ};
        }
        if (!newp) return nullptr;
        nodep->replaceWith(newp);
        VL_DO_DANGLING(m_deleter.pushDeletep(nodep), nodep);
        return newp;
    }
    // Link a type in a parameter override of classp, or in a declaration the override uses,
    // to a type classp inherits.
    void resolveInheritedRefDType(AstRefDType* nodep, AstClass* classp, bool inDecl) {
        if (nodep->typedefp() || nodep->refDTypep() || nodep->typeofp() || nodep->classOrPackagep()
            || nodep->classOrPackageOpp()) {
            return;
        }
        AstClass* memberClassp = nullptr;
        AstNode* const memberp = findClassMember(classp, nodep->name(), memberClassp /*ref*/);
        linkClassType(nodep, memberp, memberClassp);
        // An override is consumed by specialization, but a declaration is kept, so V3WidthCommit
        // checks access to the typedef from the declaring class
        if (inDecl && nodep->typedefp()) {
            nodep->classOrPackagep(memberClassp);
            m_inheritedTypeRefs.emplace(nodep);
        }
    }

public:
    // A defparam, in this instance of its module, gives the parameter at 'path' this value
    void defparamValue(const string& path, AstNodeExpr* valuep) {
        m_deleter.pushDeletep(valuep);
        m_defparamValues[path] = valuep;
    }

    // Find 'name' declared in classp or a class it extends, setting memberClassp to the declaring
    // class. V3LinkDot defers names inherited through a parameterized base until the base is
    // specialized, so each base is specialized on the way. Inherited parameters use the
    // specialized base (IEEE 1800-2023 8.25).
    AstNode* findClassMember(AstClass* classp, const string& name, AstClass*& memberClassp) {
        std::unordered_set<const AstClass*> visitedps;  // Stops on cyclic inheritance
        while (visitedps.emplace(classp).second) {
            if (AstNode* const memberp = m_memberMap.findMember(classp, name)) {
                memberClassp = classp;
                return memberp;
            }
            const AstClassExtends* const extendsp = classp->extendsp();
            if (!extendsp || extendsp->isImplements()) break;
            AstClassRefDType* const baseRefp = classRefDTypeOfNode(extendsp->childDTypep());
            if (!baseRefp) break;
            if (baseRefp->paramsp() || baseRefp->classp()->hasGParam()) {
                // Specializing would delete references ParamVisitor queued in the parameters,
                // so the name is unknown until ParamVisitor has specialized the base
                if (baseRefp->paramsp() && classp == m_visitModp && m_visitBaseQueued) break;
                if (!m_inheritBaseps.emplace(baseRefp).second) break;
                VL_RESTORER(m_modp);
                nodeDeparam(baseRefp, baseRefp->classp(), classp, classp->someInstanceName());
                m_inheritBaseps.erase(baseRefp);
            }
            classp = baseRefp->classp();
        }
        return nullptr;
    }
    bool isInheritedTypeRef(const AstRefDType* refp) const {
        return m_inheritedTypeRefs.count(refp);
    }

    void visitModp(const AstNodeModule* modp) {
        m_visitModp = modp;
        m_visitBaseQueued = false;
    }
    void visitBaseQueued(bool flag) { m_visitBaseQueued = flag; }

    // After an interface cell inside parentModp has been deparameterized
    // (rewired from template to clone), retarget REFDTYPEs that still
    // reference the old template's types so that $bits(iface_typedef)
    // evaluates with the clone's widths.
    void retargetIfaceRefs(AstNodeModule* parentModp, const string& cellName) {
        // Skip the walk when no captured reference uses this cell path
        if (!V3LinkDotIfaceCapture::hasCellPath(cellName)) return;
        AstNodeModule* const correctModp
            = V3LinkDotIfaceCapture::followCellPath(parentModp, cellName);
        if (!correctModp || correctModp->dead() || correctModp->parameterizedTemplate()) return;
        parentModp->foreach([&](AstRefDType* refp) {
            const VIfaceCaptureTag* const tagp = V3LinkDotIfaceCapture::captureTag(refp);
            if (!tagp || tagp->m_cellPath != cellName) return;
            // Only retarget REFDTYPEs owned by parentModp.
            if (V3LinkDotIfaceCapture::findOwnerModule(refp) != parentModp) return;
            if (V3LinkDotIfaceCapture::retargetRefToModule(refp, correctModp)) {
                UINFO(9, "retargetIfaceRefs: " << refp << " -> " << correctModp->prettyNameQ());
            }
        });
    }

    // Resolve deferred class-scoped values and types reachable from rootp. In
    // addition to AST children, follow typedefs, parameter types, deferred
    // localparam values, and referenced-variable dtypes. This makes the walk
    // independent of the particular dtype wrappers around a RefDType.
    void resolveDeferredDotsReachableFrom(AstNode* rootp, const AstNodeModule* modp) {
        VL_RESTORER(m_modp);
        m_modp = modp;
        DeferredResolverVisitor{*this, rootp};
    }

    AstNodeModule* nodeDeparam(AstNode* nodep, AstNodeModule* srcModp, AstNodeModule* modp,
                               const string& someInstanceName) {
        // Return new or reused de-parameterized module
        m_modp = modp;
        // Cell: Check for parameters in the instantiation.
        // We always run this, even if no parameters, as need to look for interfaces,
        // and remove any recursive references
        UINFO(4, "De-parameterize: " << nodep);
        UINFO(9, "nodeDeparam ENTER node=<"
                     << AstNode::nodeAddr(nodep) << ">" << " type=" << nodep->typeName()
                     << " srcMod=" << (srcModp ? srcModp->prettyNameQ() : "'<null>'")
                     << " srcSomeInstanceName='"
                     << (srcModp ? srcModp->someInstanceName() : string("<null>")) << "'"
                     << " parentMod=" << (modp ? modp->prettyNameQ() : "'<null>'")
                     << " parentSomeInstanceName='"
                     << (modp ? modp->someInstanceName() : string("<null>")) << "'"
                     << " inputSomeInstanceName='" << someInstanceName << "'");
        string nodeName = nodep->name();
        if (AstIfaceRefDType* const ifaceRefp = VN_CAST(nodep, IfaceRefDType)) {
            if (nodeName.empty()) nodeName = ifaceRefp->cellName();
        }
        const string instanceName
            = nodeName.empty() ? someInstanceName : (someInstanceName + "." + nodeName);

        if (AstCell* const cellp = VN_CAST(nodep, Cell)) {
            for (AstPin* const pinp : cellp->paramspList()) {
                if (pinp->paramPath().empty()) continue;
                if (!pinp->exprp()) {  // Value from the instance of the defparam's module
                    const auto it
                        = m_defparamValues.find(defparamPath(instanceName) + "." + pinp->name());
                    if (it != m_defparamValues.end()) {
                        pinp->exprp(it->second->cloneTree(false));
                        continue;
                    }
                    // No value: the defparam sets another instance of this module, or is in a
                    // generate block not built. ParamVisitor::iterateDefParams registers values
                    // before specializing any instance they may set.
                } else if (instanceName == pinp->paramPath()
                           || VString::endsWith(instanceName, "." + pinp->paramPath())) {
                    continue;
                }
                VL_DO_DANGLING(m_deleter.pushDeletep(pinp->unlinkFrBack()), pinp);
            }
            // Nested generic-iface forwarding (#7454): rewrite VarRef placeholders
            // left by V3LinkDot to concrete IfaceRefDTypes now that the enclosing
            // module has been specialized.
            resolveGenericIfaceForwardingPins(cellp->paramsp());
        }
        // Create new module name with _'s between the constants
        UINFOTREE(10, nodep, "", "cell");
        // Resolve `class::member` Dots in pin values, and in any deferred
        // lparam reachable from the pin tree, so constify sees Consts.
        resolveDeferredDotsReachableFrom(nodep, modp);
        // Evaluate all module constants
        V3Const::constifyParamsEdit(nodep);
        // Set name for warnings for when we param propagate the module
        // For AstIfaceRefDType, name() returns the modport name (often empty),
        // so use cellName() which is the actual cell instance name.
        // If both are empty (interface port, not a cell), skip appending
        // to avoid double-dots in the path.
        const string prevSrcInstanceName = srcModp->someInstanceName();
        srcModp->someInstanceName(instanceName);
        UINFO(9, "nodeDeparam SET-SRC-INST srcMod="
                     << srcModp->prettyNameQ() << " someInstanceName='"
                     << srcModp->someInstanceName() << "'" << " node=<" << AstNode::nodeAddr(nodep)
                     << ">" << " nodeType=" << nodep->typeName());

        AstNodeModule* newModp = nullptr;
        if (AstCell* const cellp = VN_CAST(nodep, Cell)) {
            newModp = cellDeparam(cellp, srcModp);
        } else if (AstIfaceRefDType* const ifaceRefDTypep = VN_CAST(nodep, IfaceRefDType)) {
            newModp = ifaceRefDeparam(ifaceRefDTypep, srcModp);
        } else if (AstClassRefDType* const classRefp = VN_CAST(nodep, ClassRefDType)) {
            newModp = classRefDeparam(classRefp, srcModp);
        } else if (AstClassOrPackageRef* const classRefp = VN_CAST(nodep, ClassOrPackageRef)) {
            newModp = classRefDeparam(classRefp, srcModp);
        } else {
            nodep->v3fatalSrc("Expected module parameterization");
        }
        // A specialized cell does not instantiate srcModp, so srcModp keeps its prior name
        if (newModp != srcModp) srcModp->someInstanceName(prevSrcInstanceName);
        // 'newModp' might be nullptr on error
        if (!newModp) return nullptr;

        // Set name for later warnings
        newModp->someInstanceName(instanceName);

        UINFO(9, "nodeDeparam EXIT  node=<"
                     << AstNode::nodeAddr(nodep) << ">" << " type=" << nodep->typeName()
                     << " srcMod=" << (srcModp ? srcModp->prettyNameQ() : "'<null>'")
                     << " srcSomeInstanceName='"
                     << (srcModp ? srcModp->someInstanceName() : string("<null>")) << "'"
                     << " newMod=" << (newModp ? newModp->prettyNameQ() : "'<null>'")
                     << " newSomeInstanceName='"
                     << (newModp ? newModp->someInstanceName() : string("<null>")) << "'");

        UINFO(8, "     Done with orig " << nodep);
        // if (debug() >= 10)
        // v3Global.rootp()->dumpTreeFile(v3Global.debugFilename("param-out.tree"));
        return newModp;
    }

    // Return, and forget, the classes specialized since the previous call
    std::vector<AstClass*> takeSpecializedClassps() {
        std::vector<AstClass*> taken;
        taken.swap(m_specializedClassps);
        return taken;
    }

    VMemberMap& memberMap() { return m_memberMap; }

    // Clone every root, keeping its specialization as the live root.
    void cloneRoots(AstNetlist* netlistp) {
        std::vector<AstNodeModule*> rootps;
        for (AstNodeModule* const modp : netlistp->modulespList()) {
            if (VN_IS(modp, Module) && !modp->dead() && modp->isTop()) rootps.push_back(modp);
        }
        for (AstNodeModule* const srcModp : rootps) {
            AstNodeModule* const newModp = defaultClone(srcModp);
            // Not a top, so elaboration starts at the specialization only
            srcModp->level(newModp->level() + 1);
        }
    }

    // Retire every source module, including unused ones; only clones stay live.
    void retireSourceModules(AstNetlist* netlistp) {
        for (AstNodeModule* const modp : netlistp->modulespList()) {
            if (modp->parameterizedTemplate()) modp->dead(true);
        }
    }
    // CONSTRUCTORS
    explicit ParamProcessor(AstNetlist* nodep)
        : m_hierBlocks{v3Global.opt.hierBlocks(), nodep} {
        for (AstNodeModule* const modp : nodep->modulespList()) {
            m_allModuleNames.insert(modp->name());
            // Every source module is a template; elaboration uses its clones.
            if (elaboratesOnClones(modp)) modp->parameterizedTemplate(true);
        }
    }
    ~ParamProcessor() = default;
    VL_UNCOPYABLE(ParamProcessor);
};

//######################################################################
// Record classes that are referenced with parameter pins

class ClassRefUnlinkerVisitor final : public VNVisitor {

public:
    explicit ClassRefUnlinkerVisitor(AstNetlist* netlistp) { iterate(netlistp); }
    void visit(AstClassOrPackageRef* nodep) override {
        if (nodep->paramsp()) {
            if (AstClass* const classp = VN_CAST(nodep->classOrPackageSkipp(), Class)) {
                if (classp->hasGParam()) {  // Template, removed below
                    // Check if this ClassOrPackageRef is the lhsp of a DOT node
                    AstDot* const dotp = VN_CAST(nodep->backp(), Dot);
                    if (dotp && dotp->lhsp() == nodep) {
                        // Replace DOT with just its rhsp to avoid leaving DOT with null lhsp
                        dotp->replaceWith(dotp->rhsp()->unlinkFrBack());
                        VL_DO_DANGLING2(pushDeletep(dotp), dotp, nodep);
                    } else {
                        VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
                    }
                }
            }
        }
    }
    void visit(AstClass* nodep) override {}  // don't iterate inside classes
    void visit(AstNode* nodep) override { iterateChildren(nodep); }
};

//######################################################################
//  Relink RefDType nodes to point to parameterized classes' type parameters

class ParamClassRefDTypeRelinkVisitor final : public VNVisitor {

    ParamProcessor& m_processor;  // Finds members through bases, knows inherited links

    // Owner-tracking state for the post-clone REFDTYPE typedef retargeting
    // (see retargetRefDType()). m_ownerModp is the most recently entered
    // AstNodeModule (or AstClass). m_origNameToClone / m_ambiguous are
    // rebuilt lazily on the first AstRefDType visit per owner; the
    // m_ownerMapForp cache key avoids rebuilding when the owner is unchanged
    // (e.g. across siblings under the same parent).
    AstNodeModule* m_ownerModp = nullptr;
    AstNodeModule* m_ownerMapForp = nullptr;  // Owner for which m_origNameToClone was last built
    std::unordered_map<std::string, AstClass*> m_origNameToClone;
    std::unordered_set<std::string> m_ambiguous;  // Original names that map to more than one clone

    // Key of a class's template, as a specialization shares the origName and scope of the
    // template, while same-named classes of different packages differ in scope
    static string classKey(const AstClass* classp) {
        return classp->dtypeNameScope() + classOrigName(classp);
    }

    void ensureOwnerMap() {
        if (m_ownerMapForp == m_ownerModp) return;
        m_ownerMapForp = m_ownerModp;
        m_origNameToClone.clear();
        m_ambiguous.clear();
        if (!m_ownerModp) return;
        // Skip bare/generic class templates: their bodies are not
        // authoritative for any specialization, and their self-typedefs
        // (e.g. `typedef cls#(P,Q) this_type;` inside a parameterized class)
        // would otherwise be treated as ground truth and cause REFDTYPEs in
        // the body to be retargeted at the bare template.
        if (AstClass* const ownerClassp = VN_CAST(m_ownerModp, Class)) {
            if (ownerClassp->hasGParam()) return;
        }
        for (AstNode* const sp : m_ownerModp->stmtspList()) {
            AstTypedef* const tdp = VN_CAST(sp, Typedef);
            if (!tdp) continue;
            AstClassRefDType* const crdtp = VN_CAST(tdp->subDTypep(), ClassRefDType);
            if (!crdtp || !crdtp->classp()) continue;
            AstClass* const targetp = crdtp->classp();
            // A typedef pointing at a still-generic template is a forward
            // declaration / unresolved reference, not ground truth.
            if (targetp->hasGParam()) continue;
            const std::string origName = classKey(targetp);
            const auto pair = m_origNameToClone.emplace(origName, targetp);
            // Two locally-resolved typedefs pointing at different
            // specializations of the same template -> ambiguous; we cannot
            // safely guess which one a stripped REFDTYPE meant.
            if (!pair.second && pair.first->second != targetp) m_ambiguous.insert(origName);
        }
    }

    // A class's name before specialization (e.g. "holder" for "holder__Tz1").
    static string classOrigName(const AstClass* classp) {
        return classp->origName().empty() ? classp->name() : classp->origName();
    }

    // Re-resolve REFDTYPE.typedefp/refDTypep using the containing module's
    // own resolved typedef chain. The eager retargeting in moduleFindOrClone
    // blindly retargets every captured entry to whichever sibling clone is
    // being created, so when a referenced parameterized class is cloned more
    // than once (e.g. driver -> driver__I5 + driver__I6), the second sibling
    // stomps the bindings made by the first. By this point each owner's
    // typedefs have been correctly bound (via classRefDeparam), so we use
    // those local typedefs as ground truth.
    void retargetRefDType(AstRefDType* refp) {
        if (!m_ownerModp) return;
        // An inherited member is not named through an owner's typedef
        if (m_processor.isInheritedTypeRef(refp)) return;

        // IEEE 1800-2023 8.25.1: a bare class-qualified reference to the class
        // being compiled means the current specialization, but V3LinkDot binds
        // it to the default instance, so a typedef reached through it widens
        // with the template's defaults (#8348). Rebind it to the
        // specialization's own typedef.
        if (AstClass* const ownerClassp = VN_CAST(m_ownerModp, Class)) {
            if (!ownerClassp->hasGParam() && !refp->paramsp()) {
                // What the reference resolves to: the class it is qualified
                // by, as an inherited typedef's owner is a base, else its
                // typedef's owner if linked.
                const AstClass* refClassp = nullptr;
                if (const AstClassOrPackageRef* const classRefp
                    = VN_CAST(refp->classOrPackageOpp(), ClassOrPackageRef)) {
                    refClassp = VN_CAST(classRefp->classOrPackageSkipp(), Class);
                } else if (AstTypedef* const tdp = refp->typedefp()) {
                    refClassp = VN_CAST(V3LinkDotIfaceCapture::findOwnerModule(tdp), Class);
                }
                // Same originating class => bare self reference (another
                // specialization would carry #(), rejected above).
                if (refClassp && refClassp != ownerClassp
                    && classOrigName(refClassp) == classOrigName(ownerClassp)) {
                    AstClass* memberClassp = nullptr;
                    AstTypedef* const selfTdp
                        = VN_CAST(m_processor.findClassMember(ownerClassp, refp->name(),
                                                              memberClassp /*ref*/),
                                  Typedef);
                    if (selfTdp) {
                        UINFO(9, "post-param REFDTYPE self-reference retarget: "
                                     << refp << " from " << refClassp->name() << " to "
                                     << ownerClassp->name());
                        refp->typedefp(selfTdp);
                        refp->classOrPackagep(memberClassp);
                        refp->refDTypep(selfTdp->subDTypep());
                        return;
                    }
                }
            }
        }

        AstTypedef* const oldTdp = refp->typedefp();
        if (!oldTdp) return;
        AstClass* const oldOwnerp = VN_CAST(V3LinkDotIfaceCapture::findOwnerModule(oldTdp), Class);
        if (!oldOwnerp) return;

        ensureOwnerMap();
        if (m_origNameToClone.empty()) return;
        const std::string origName = classKey(oldOwnerp);
        if (m_ambiguous.count(origName)) {
            // The owner has two locally-resolved typedefs pointing at
            // different specializations of the same template, e.g.:
            //   typedef driver #(.IW(5)) drv5_t;
            //   typedef driver #(.IW(6)) drv6_t;
            // A stripped REFDTYPE only carries the origName, so we cannot
            // tell which sibling it meant; leave it alone.
            UINFO(9, "post-param REFDTYPE retarget skipped (ambiguous owner '" << origName
                                                                               << "'): " << refp);
            return;
        }
        const auto it = m_origNameToClone.find(origName);
        if (it == m_origNameToClone.end()) return;
        AstClass* const correctClassp = it->second;
        if (correctClassp == oldOwnerp) return;
        AstTypedef* const newTdp
            = V3LinkDotIfaceCapture::findTypedefInModule(correctClassp, refp->name());
        if (!newTdp) {
            // The owner map says correctClassp is the right specialization,
            // but it does not declare a typedef named refp->name(). Caveats
            // of findTypedefInModule (e.g. typedef declared in a base class,
            // not the specialization we resolved to) can land us here.
            UINFO(9, "post-param REFDTYPE retarget skipped (no typedef '"
                         << refp->name() << "' in " << correctClassp->name() << "): " << refp);
            return;
        }
        // typedefp / classOrPackagep / refDTypep must agree. If newTdp lacks
        // a subDTypep we cannot keep all three in sync, so skip the entire
        // retarget rather than leaving the REFDTYPE half-updated.
        if (!newTdp->subDTypep()) {
            UINFO(9, "post-param REFDTYPE retarget skipped (newTdp has null subDTypep): " << refp);
            return;
        }
        refp->typedefp(newTdp);
        refp->classOrPackagep(correctClassp);
        refp->refDTypep(newTdp->subDTypep());
        UINFO(9, "post-param REFDTYPE re-resolve: " << refp << " from " << oldOwnerp->name()
                                                    << " to " << correctClassp->name());
    }

public:
    ParamClassRefDTypeRelinkVisitor(AstNetlist* netlistp, ParamProcessor& processor)
        : m_processor{processor} {
        iterate(netlistp);
    }
    void visit(AstNodeModule* nodep) override {
        VL_RESTORER(m_ownerModp);
        m_ownerModp = nodep;
        iterateChildren(nodep);
    }
    void visit(AstRefDType* nodep) override {
        iterateChildren(nodep);
        // Redirect a reference to a class template's type parameter to its default clone
        if (AstParamTypeDType* const paramtypep = VN_CAST(nodep->refDTypep(), ParamTypeDType)) {
            if (AstParamTypeDType* const newp
                = defaultCloneMember(m_processor.memberMap(), paramtypep)) {
                nodep->refDTypep(newp);
                nodep->classOrPackagep(VN_AS(newp->aboveLoopp(), Class));
            }
        }
        // Retarget REFDTYPE.typedefp using the current owner's own
        // resolved typedefs as ground truth (handles sibling-clone stomping).
        retargetRefDType(nodep);
    }
    void visit(AstNode* nodep) override { iterateChildren(nodep); }
};

//######################################################################
// Process parameter top state

class ParamState final {
public:
    // STATE - across all visitors
    std::vector<AstClass*> m_paramClasses;  // Parameterized classes
    std::vector<AstDot*> m_dots;  // Dot references to process
    // Work queue keyed by (!isIface, level) so interfaces are always processed
    // before non-interfaces.  This ensures interface clones have their types
    // properly widthed before any module that references those types.
    using WQKey = std::pair<bool, int>;
    std::multimap<WQKey, AstNodeModule*> m_workQueueNext;  // Modules left to process
    // Map from AstNodeModule to set of all AstNodeModules that instantiates it.
    std::unordered_map<AstNodeModule*, std::unordered_set<AstNodeModule*>> m_parentps;
};

//######################################################################
// Process parameter visitor

class ParamVisitor final : public VNVisitor {
    // NODE STATE
    // AstNodeModule::user1 -> bool: already fixed level (temporary)
    // AstNodeDType::user2  -> bool: already visited from typedef

    // STATE - across all visitors
    ParamState& m_state;  // Common state
    ParamProcessor m_processor;  // De-parameterize a cell, build modules
    GenForUnroller m_unroller;  // Unroller for AstGenFor

    bool m_iterateModule = false;  // Iterating module body
    string m_unlinkedTxt;  // Text for AstUnlinkedRef
    // Cells left to process (in current module), keyed by (!isIface, !inClassExtends)
    std::multimap<std::pair<bool, bool>, AstNode*> m_cellps;
    std::unordered_map<const AstNode*, std::string>
        m_genHierNames;  // Maps ast nodes to generated hierarchy names
    std::map<const AstRefDType*, bool>
        m_isCircular;  // Stores information whether `AstRefDType` is circular
    using VarsByName = std::unordered_map<std::string, AstVar*>;
    // Persists across modules; one specialized interface clone serves every module bound to it
    std::unordered_map<const AstNodeModule*, VarsByName> m_ifaceParams;

    // STATE - for current visit position (use VL_RESTORER)
    AstNodeModule* m_modp = nullptr;  // Module iterating
    std::unordered_set<std::string> m_ifacePortNames;  // Interface port names in current module
    std::unordered_map<std::string, AstCell*>
        m_ifaceInstCells;  // Local interface instance cells in current module, keyed by name
    VarsByName m_modIfaceRefs;  // Interface-ref Vars in current module, keyed by name
    bool m_modIfaceRefsDone = false;  // m_modIfaceRefs has been gathered for m_modp
    string m_generateHierName;  // Generate portion of hierarchy name
    bool m_inGenerateCond = false;  // Traversing a generate condition; see iterateGenerateCond
    bool m_inClassExtends = false;  // Traversing the base of a class

    // METHODS

    // Register the defparams of a scope, before an instance they set is specialized, possibly
    // early as an interface (see visit(AstDefParam))
    void iterateDefParams(AstNode* stmtsp) {
        for (AstNode* const nodep : VNList<AstNode>{stmtsp}) {
            if (AstDefParam* const defParamp = VN_CAST(nodep, DefParam)) {
                iterate(defParamp);
            } else if (const AstGenBlock* const blockp = VN_CAST(nodep, GenBlock)) {
                // Unnamed, so in this scope (see LinkDotFindVisitor::visit(AstGenBlock))
                if (blockp->name().empty()) iterateDefParams(blockp->itemsp());
            }
        }
    }

    void processWorkQ() {
        UASSERT(!m_iterateModule, "Should not nest");
        std::multimap<ParamState::WQKey, AstNodeModule*> workQueue;
        m_generateHierName = "";
        m_iterateModule = true;

        // Visit all cells under module, recursively
        while (true) {
            // Classes specialized since the last pass still need their bodies elaborated
            for (AstClass* const classp : m_processor.takeSpecializedClassps()) {
                m_state.m_workQueueNext.emplace(ParamState::WQKey{true, classp->level()}, classp);
            }
            if (workQueue.empty()) std::swap(workQueue, m_state.m_workQueueNext);
            if (workQueue.empty()) break;

            const auto itm = workQueue.cbegin();
            AstNodeModule* const modp = itm->second;
            workQueue.erase(itm);
            m_processor.visitModp(modp);
            // Starting a new module, so what was learned about the last one no longer holds.
            v3Global.rootp()->clearContainingModules();

            // Process once; note user2 will be cleared on specialization, so we will do the
            // specialized module if needed
            if (!modp->user2SetOnce()) {
                UINFO(9, "processWorkQ module begin mod='"
                             << modp->name() << "' orig='" << modp->origName() << "'"
                             << " someInstanceName='" << modp->someInstanceName() << "'"
                             << " hasGParam=" << (modp->hasGParam() ? "yes" : "no")
                             << " dead=" << (modp->dead() ? "yes" : "no"));

                // TODO: this really should be an assert, but classes and hier_blocks are
                // special...
                if (modp->someInstanceName().empty()) modp->someInstanceName(modp->origName());

                // Iterate the body
                {
                    VL_RESTORER(m_modp);
                    VL_RESTORER_CLEAR(m_ifacePortNames);
                    VL_RESTORER_CLEAR(m_ifaceInstCells);
                    VL_RESTORER_CLEAR(m_modIfaceRefs);
                    VL_RESTORER(m_modIfaceRefsDone);
                    m_modp = modp;
                    m_modIfaceRefsDone = false;
                    iterateDefParams(modp->stmtsp());
                    iterateChildren(modp);
                }
            }

            // Process interface cells, then non-interface cells, which may reference an interface
            // cell. Specialize the base of a class before the rest, whose parameter overrides may
            // use names it inherits.
            while (!m_cellps.empty()) {
                const auto itim = m_cellps.cbegin();
                AstNode* const cellp = itim->second;
                // Past the references under a class base, the base is specialized
                if (itim->first == std::make_pair(true, true)) m_processor.visitBaseQueued(false);
                m_cellps.erase(itim);

                // Consume the generated hierarchy name for the node
                string genHierName;
                const auto genHierIt = m_genHierNames.find(cellp);
                if (genHierIt != m_genHierNames.end()) {
                    genHierName = std::move(genHierIt->second);
                    m_genHierNames.erase(genHierIt);
                }

                AstNodeModule* srcModp = nullptr;
                if (const AstCell* modCellp = VN_CAST(cellp, Cell)) {
                    srcModp = modCellp->modp();
                } else if (const AstClassOrPackageRef* classRefp
                           = VN_CAST(cellp, ClassOrPackageRef)) {
                    srcModp = classRefp->classOrPackageSkipp();
                    if (VN_IS(classRefp->classOrPackageNodep(), ParamTypeDType)) continue;
                } else if (const AstClassRefDType* classRefp = VN_CAST(cellp, ClassRefDType)) {
                    srcModp = classRefp->classp();
                } else if (const AstIfaceRefDType* ifaceRefp = VN_CAST(cellp, IfaceRefDType)) {
                    srcModp = ifaceRefp->ifacep();
                } else {
                    cellp->v3fatalSrc("Expected module parameterization");
                }
                if (!srcModp) continue;

                // Update path
                const string someInstanceName = modp->someInstanceName() + genHierName;

                // Apply parameter specialization
                if (AstNodeModule* const newModp
                    = m_processor.nodeDeparam(cellp, srcModp, modp, someInstanceName)) {

                    if (VN_IS(srcModp, Iface)) {
                        logTemplateLeakRefs(modp, srcModp, "after queued nodeDeparam", cellp);
                        // After the interface cell is rewired to its clone,
                        // retarget REFDTYPEs in the parent module that still
                        // reference the template interface's types.
                        if (V3LinkDotIfaceCapture::enabled()) {
                            if (const AstCell* const modCellp = VN_CAST(cellp, Cell)) {
                                if (newModp != srcModp) {
                                    m_processor.retargetIfaceRefs(modp, modCellp->name());
                                }
                            }
                        }
                    }

                    // Add the (now potentially specialized) child module to the work queue
                    workQueue.emplace(ParamState::WQKey{!VN_IS(newModp, Iface), newModp->level()},
                                      newModp);

                    // Add to the hierarchy registry
                    m_state.m_parentps[newModp].insert(modp);

                    // Eagerly specialize nested iface cells, even when the parent uses defaults,
                    // so their types have correct widths before sibling module cells run.
                    if (VN_IS(newModp, Iface)) { specializeNestedIfaceCells(newModp); }
                }
            }
        }

        m_iterateModule = false;
    }

    // Extract the base reference name from a dotted VarXRef (e.g., "iface.FOO" -> "iface")
    static string getRefBaseName(const AstVarXRef* refp) {
        const string dotted = refp->dotted();
        if (dotted.empty()) return "";
        return dotted.substr(0, dotted.find('.'));
    }

    // Debug-only diagnostic (requires --debugi-V3Param 9).
    // Walks parentModp looking for RefDTypes or VarRefs whose typedef,
    // refDType, or variable target is still owned by templateModp (the
    // unspecialized interface template).  Any such "leak" indicates a
    // pointer that was not properly redirected to the clone during
    // deparameterization.  Logs each leak with ancestry for triage.
    void logTemplateLeakRefs(AstNodeModule* parentModp, AstNodeModule* templateModp,
                             const char* stage, AstNode* contextp) {
        if (debug() < 9 || !parentModp || !templateModp || !VN_IS(templateModp, Iface)) return;
        // LCOV_EXCL_START  // Debug-only diagnostic
        int leakCount = 0;
        const auto ancestryOf = [](const AstNode* nodep) {
            string ancestry;
            for (const AstNode* curp = nodep; curp; curp = curp->backp()) {
                if (!ancestry.empty()) ancestry += "<-";
                ancestry += curp->typeName();
                if (VN_IS(curp, NodeModule) || VN_IS(curp, Netlist) || VN_IS(curp, TypeTable)) {
                    break;
                }
            }
            return ancestry;
        };

        parentModp->foreach([&](AstRefDType* refp) {
            if (refp->typedefp()) {
                AstNodeModule* const tdOwnerp
                    = V3LinkDotIfaceCapture::findOwnerModule(refp->typedefp());
                if (tdOwnerp == templateModp) {
                    ++leakCount;
                    UINFO(9, "TEMPLATE-LEAK "
                                 << stage << " parent=" << parentModp->prettyNameQ()
                                 << " template=" << templateModp->prettyNameQ() << " contextType="
                                 << (contextp ? contextp->typeName() : string("<null>"))
                                 << " contextName="
                                 << (contextp ? contextp->prettyNameQ() : "'<null>'")
                                 << " leak=REFDTYPE typedef owner" << " ref=<"
                                 << AstNode::nodeAddr(refp) << ">" << " refName="
                                 << refp->prettyNameQ() << " ancestry=" << ancestryOf(refp));
                }
            }
            if (refp->refDTypep()) {
                AstNodeModule* const rdOwnerp
                    = V3LinkDotIfaceCapture::findOwnerModule(refp->refDTypep());
                if (rdOwnerp == templateModp) {
                    ++leakCount;
                    UINFO(9, "TEMPLATE-LEAK "
                                 << stage << " parent=" << parentModp->prettyNameQ()
                                 << " template=" << templateModp->prettyNameQ() << " contextType="
                                 << (contextp ? contextp->typeName() : string("<null>"))
                                 << " contextName="
                                 << (contextp ? contextp->prettyNameQ() : "'<null>'")
                                 << " leak=REFDTYPE refDType owner" << " ref=<"
                                 << AstNode::nodeAddr(refp) << ">" << " refName="
                                 << refp->prettyNameQ() << " ancestry=" << ancestryOf(refp));
                }
            }
        });

        parentModp->foreach([&](AstVarRef* varrefp) {
            if (!varrefp->varp()) return;
            AstNodeModule* const varOwnerp
                = V3LinkDotIfaceCapture::findOwnerModule(varrefp->varp());
            if (varOwnerp != templateModp) return;
            ++leakCount;
            UINFO(9, "TEMPLATE-LEAK "
                         << stage << " parent=" << parentModp->prettyNameQ()
                         << " template=" << templateModp->prettyNameQ()
                         << " contextType=" << (contextp ? contextp->typeName() : string("<null>"))
                         << " contextName=" << (contextp ? contextp->prettyNameQ() : "'<null>'")
                         << " leak=VARREF target owner" << " ref=<" << AstNode::nodeAddr(varrefp)
                         << ">" << " var=" << varrefp->prettyNameQ()
                         << " ancestry=" << ancestryOf(varrefp));
        });

        if (leakCount > 0) {
            UINFO(9, "TEMPLATE-LEAK summary stage='"
                         << stage << "' parent=" << parentModp->prettyNameQ()
                         << " template=" << templateModp->prettyNameQ() << " count=" << leakCount);
        }
        // LCOV_EXCL_STOP
    }

    // Flag hierarchical refs, and specparam refs unless allowed, in a parameter value.
    // Single top-down pass.
    void checkParamNotHierRecurse(AstNode* nodesp, bool specparamOk = false,
                                  bool underTypeQuery = false) {
        for (AstNode* const nodep : VNList<AstNode>{nodesp}) {
            // Refs read only for their type ($bits etc.) are allowed
            const AstAttrOf* const attrp = VN_CAST(nodep, AttrOf);
            const bool childUnderQuery
                = underTypeQuery || (attrp && attrp->attrType().isTypeQuery());
            if (const AstVarXRef* const refp = VN_CAST(nodep, VarXRef)) {
                // Allow hierarchical ref to interface params through interface/modport ports
                // or local interface instances
                bool isIfaceRef = false;
                if (refp->varp() && refp->varp()->isIfaceParam()) {
                    const string refname = getRefBaseName(refp);
                    isIfaceRef
                        = !refname.empty()
                          && (m_ifacePortNames.count(refname) || m_ifaceInstCells.count(refname));
                }
                if (!isIfaceRef && !underTypeQuery) {
                    refp->v3warn(HIERPARAM, "Parameter values cannot use hierarchical values"
                                            " (IEEE 1800-2023 6.20.2)");
                }
            } else if (AstVarRef* const refp = VN_CAST(nodep, VarRef)) {
                if (!specparamOk && refp->varp()->varType() == VVarType::SPECPARAM) {
                    refp->v3error("Parameter values and generate conditions cannot use specparam "
                                  << refp->prettyNameQ() << " (IEEE 1800-2023 6.20.5, 27.3)");
                    refp->replaceWith(new AstConst{refp->fileline(), AstConst::Unsized32{}, 1});
                    VL_DO_DANGLING(pushDeletep(refp), refp);
                    continue;
                }
            } else if (AstNodeFTaskRef* const refp = VN_CAST(nodep, NodeFTaskRef)) {
                if (refp->dotted() != "") {
                    refp->v3error("Parameter values cannot call hierarchical functions"
                                  " (IEEE 1800-2023 6.20.2)");
                    // The function may be unlinked (see ParamTop), so widthing must not see it
                    refp->replaceWith(new AstConst{refp->fileline(), AstConst::Unsized32{}, 1});
                    VL_DO_DANGLING(pushDeletep(refp), refp);
                    continue;
                }
            }
            checkParamNotHierRecurse(nodep->op1p(), specparamOk, childUnderQuery);
            checkParamNotHierRecurse(nodep->op2p(), specparamOk, childUnderQuery);
            checkParamNotHierRecurse(nodep->op3p(), specparamOk, childUnderQuery);
            checkParamNotHierRecurse(nodep->op4p(), specparamOk, childUnderQuery);
        }
    }

    // Deparameterize and constify nested interface cells within ifaceModp.
    void specializeNestedIfaceCells(AstNodeModule* ifaceModp) {
        for (AstNode* const stmtp : ifaceModp->stmtspList()) {
            AstCell* const nestedCellp = VN_CAST(stmtp, Cell);
            if (!nestedCellp) continue;
            if (!VN_IS(nestedCellp->modp(), Iface)) continue;
            if (!nestedCellp->paramsp()) continue;

            AstNodeModule* const nestedSrcModp = nestedCellp->modp();
            if (AstNodeModule* const nestedNewModp = m_processor.nodeDeparam(
                    nestedCellp, nestedSrcModp, ifaceModp, ifaceModp->someInstanceName())) {
                if (nestedNewModp != nestedSrcModp) {
                    // Constify the nested clone's params so its types have correct widths.
                    for (AstNode* const sp : nestedNewModp->stmtspList()) {
                        if (AstVar* const varp = VN_CAST(sp, Var)) {
                            if (varp->isParam() && varp->valuep()) {
                                V3Const::constifyParamsEdit(varp);
                                cleanTwoStateParamValue(varp);
                            }
                        }
                    }
                    // Retarget REFDTYPEs in the outer clone to the nested clone's types.
                    if (V3LinkDotIfaceCapture::enabled()) {
                        m_processor.retargetIfaceRefs(ifaceModp, nestedCellp->name());
                    }
                    specializeNestedIfaceCells(nestedNewModp);
                }
            }
        }
    }

    // Check if cell parameters reference interface ports or local interface instances
    bool cellParamsReferenceIfacePorts(AstCell* cellp) {
        if (!cellp->paramsp()) return false;

        for (AstNode* const nodep : cellp->paramspList()) {
            if (AstPin* const pinp = VN_CAST(nodep, Pin)) {
                if (AstNode* const exprp = pinp->exprp()) {
                    if (const AstVarXRef* const refp = VN_CAST(exprp, VarXRef)) {
                        const string refname = getRefBaseName(refp);
                        if (!refname.empty()
                            && (m_ifacePortNames.count(refname)
                                || m_ifaceInstCells.count(refname)))
                            return true;
                    }
                }
            }
        }
        return false;
    }

    // Split interface array port 'portp' into a variable for each of its elements, in the
    // dimensions of 'dtypep' inwards. 'suffix' is the name suffix of the dimensions outside
    // 'dtypep'.
    void expandIfaceArrayPortDimensions(AstVar* portp, AstNodeDType* dtypep,
                                        const std::string& suffix) {
        const AstUnpackArrayDType* const arrp = VN_CAST(dtypep->skipRefp(), UnpackArrayDType);
        // Base case: add the element variable when no dimensions left
        if (!arrp) {
            AstVar* const varp = portp->cloneTree(false);
            varp->user2(false);  // Not visited yet; the clone copied the port's mark
            varp->name(portp->name() + suffix);
            varp->origName(portp->origName() + suffix);
            if (AstNodeDType* const oldp = varp->childDTypep()) {
                VL_DO_DANGLING(pushDeletep(oldp->unlinkFrBack()), oldp);
            }
            varp->dtypep(nullptr);
            varp->childDTypep(portp->subDTypep()->elemDTypep()->cloneTree(false));
            portp->addNextHere(varp);
            return;
        }

        // Enumerate the current dimension given by 'arrp'
        // Each element is added right after 'portp', so go from right to left,
        // to end with an enumeration from the left index to the right index.
        for (const int n : arrp->declRange().seqRightToLeft()) {
            const std::string s = suffix + "__BRA__" + AstNode::encodeNumber(n) + "__KET__";
            expandIfaceArrayPortDimensions(portp, arrp->subDTypep(), s);
        }
    }

    // Add the elements of instance array 'arrayedCellp' in the dimensions from 'rangep' inwards.
    // 'suffix' and 'idx' are the name suffix and row-major position (each dimension counted from
    // the left) of the dimensions outside 'rangep'. For an array of interfaces, 'ifaceVarp' is
    // the variable referencing the whole array (see V3LinkCells), which is also split into
    // variables referencing the elements.
    void expandCellArrayDimensions(AstCell* arrayedCellp, AstVar* ifaceVarp,
                                   const AstRange* rangep, const std::string& suffix, int idx) {
        // Base case: insert the element when no dimensions left
        if (!rangep) {
            AstCell* const elemp = arrayedCellp->cloneTree(false);
            elemp->name(arrayedCellp->name() + suffix);
            elemp->origName(arrayedCellp->origName() + suffix);
            elemp->arrayIdx(idx);
            arrayedCellp->addNextHere(elemp);
            if (ifaceVarp) {
                AstIfaceRefDType* const irefp
                    = VN_AS(ifaceVarp->subDTypep()->elemDTypep(), IfaceRefDType)->cloneTree(false);
                irefp->cellp(elemp);
                irefp->cellName(elemp->name());
                // Named like the variable of any interface cell (see V3LinkCells)
                AstVar* const varp = ifaceVarp->cloneTree(false);
                varp->name(elemp->name() + "__Viftop");
                varp->origName(elemp->origName() + "__Viftop");
                if (AstNodeDType* const oldp = varp->childDTypep()) {
                    VL_DO_DANGLING(pushDeletep(oldp->unlinkFrBack()), oldp);
                }
                varp->dtypep(nullptr);
                varp->childDTypep(irefp);
                ifaceVarp->addNextHere(varp);
            }
            return;
        }

        // Enumerate the current dimension given by 'rangep'
        // Each element is added right after 'arrayedCellp', so go from right to left,
        // to end with an enumeration from the left index to the right index.
        idx = (idx + 1) * rangep->elementsConst();
        const AstRange* const subRangep = VN_AS(rangep->nextp(), Range);
        for (const int n : rangep->seqRightToLeft()) {
            const std::string s = suffix + "__BRA__" + AstNode::encodeNumber(n) + "__KET__";
            expandCellArrayDimensions(arrayedCellp, ifaceVarp, subRangep, s, --idx);
        }
    }

    // A generic visitor for cells and class refs
    void visitCellOrClassRef(AstNode* nodep, bool isIface) {
        // Must do ifaces first, so push to list and do in proper order
        m_genHierNames.emplace(nodep, m_generateHierName);

        // Deparameterize iface cells early so types are available for lparams.
        if (isIface && VN_CAST(nodep, Cell) && VN_CAST(nodep, Cell)->paramsp()) {
            AstCell* const cellp = VN_CAST(nodep, Cell);
            // A pin through a generate block is only linked once the block is elaborated
            bool pinsLinked = true;
            for (AstPin* const pinp : VNList<AstPin>{cellp->pinsp()}) {
                if (unlinkedGenBlockPinRef(pinp->exprp())) pinsLinked = false;
            }
            if (pinsLinked && !cellParamsReferenceIfacePorts(cellp)) {
                AstNodeModule* const srcModp = cellp->modp();
                AstNodeModule* const newModp = m_processor.nodeDeparam(
                    cellp, srcModp, m_modp, m_modp->someInstanceName() + m_generateHierName);
                // Retarget template REFDTYPEs to the clone's types.
                if (V3LinkDotIfaceCapture::enabled() && cellp->modp() != srcModp) {
                    m_processor.retargetIfaceRefs(m_modp, cellp->name());
                }
                // Specialize nested iface cells even when the parent uses default parameters.
                if (newModp) { specializeNestedIfaceCells(newModp); }
            }
        }

        // Visit parameters in the instantiation.
        iterateChildren(nodep);
        // A generate condition is folded and deleted before the drain loop runs, so
        // queueing from one only leaves a dangling pointer.  See iterateGenerateCond.
        if (!m_inGenerateCond)
            m_cellps.emplace(std::make_pair(!isIface, !m_inClassExtends), nodep);
    }

    // VISITORS
    void visit(AstClassExtends* nodep) override {
        VL_RESTORER(m_inClassExtends);
        m_inClassExtends = true;
        m_processor.visitBaseQueued(true);
        iterateChildren(nodep);
    }
    void visit(AstNodeModule* nodep) override {
        if (nodep->recursiveClone()) nodep->dead(true);  // Fake, made for recursive elimination
        if (nodep->dead()) return;  // Marked by LinkDot (and above)
        UINFO(9, "V3Param: visit module name=" << nodep->prettyNameQ() << " orig='"
                                               << nodep->origName() << "' someInstanceName='"
                                               << nodep->someInstanceName() << "' hasGParam="
                                               << (nodep->hasGParam() ? "yes" : "no")
                                               << " dead=" << (nodep->dead() ? "yes" : "no"));
        if (AstClass* const classp = VN_CAST(nodep, Class)) {
            if (classp->hasGParam()) {
                // Don't enter into a definition.
                // If a class is used, it will be visited through a reference and cloned
                m_state.m_paramClasses.push_back(classp);
                return;
            }
        }

        if (m_iterateModule) {  // Iterating from processWorkQ
            UINFO(4, " MOD-under-MOD.  " << nodep);
            // Delay until current module is done.
            // processWorkQ() (which we are returning to) will process nodep later
            m_state.m_workQueueNext.emplace(
                ParamState::WQKey{!VN_IS(nodep, Iface), nodep->level()}, nodep);
            return;
        }

        // Start traversal at root-like things
        if (nodep->isTop()  // Tops
            || VN_IS(nodep, Class)  //  Moved classes
            || VN_IS(nodep, Package)) {  // Likewise haven't done wrapTopPackages yet
            m_state.m_workQueueNext.emplace(
                ParamState::WQKey{!VN_IS(nodep, Iface), nodep->level()}, nodep);
            processWorkQ();
        }
    }

    bool isCircularType(const AstRefDType* nodep) {
        const auto iter = m_isCircular.emplace(nodep, true);
        if (!iter.second) return iter.first->second;
        if (const AstRefDType* const subDTypep = VN_CAST(nodep->subDTypep(), RefDType)) {
            const bool ret = isCircularType(subDTypep);
            iter.first->second = ret;
            return ret;
        }
        iter.first->second = false;
        return false;
    }

    void visit(AstRefDType* nodep) override {
        const bool isCircular = isCircularType(nodep);
        // A module-body `typedef C#(Cfg)::t alias` the deferred pin/param walk
        // never reached would survive to V3Width unlinked. If its alias chain is
        // broken, run the same deferred resolution here.
        if (!isCircular && nodep->typedefp() && !nodep->skipRefOrNullp()) {
            m_processor.resolveDeferredDotsReachableFrom(nodep, m_modp);
        }
        if (isCircular) {
            nodep->v3error("Typedef's type is circular: " << nodep->prettyName());
        } else if (nodep->typedefp() && nodep->subDTypep()
                   && (VN_IS(nodep->subDTypep()->skipRefOrNullp(), IfaceRefDType)
                       || VN_IS(nodep->subDTypep()->skipRefOrNullp(), ClassRefDType))
                   && !nodep->skipRefp()->user2SetOnce()) {
            // The visit() function for every valid nodep->skipRefp() type below
            // must include a `user2SetOnce()` check to avoid adding duplicate
            // nodes to m_cellps
            iterate(nodep->skipRefp());
        }
        iterateChildren(nodep);
    }
    void visit(AstCell* nodep) override {
        if (nodep->rangep() && nodep->arrayIdx() < 0) {
            // Type check the ranges
            for (AstRange* rangep = nodep->rangep(); rangep;
                 rangep = VN_AS(rangep->nextp(), Range)) {
                rangep = VN_AS(V3Width::widthParamsEdit(rangep), Range);
            }
            // If it's an interface, pick up the corresponding AstIfaceRefDType variable
            AstVar* const ifaceVarp = [&]() -> AstVar* {
                if (!VN_IS(nodep->modp(), Iface)) return nullptr;
                // The variable referencing the whole array, right after the cell (see V3LinkCells)
                AstVar* const varp = VN_CAST(nodep->nextp(), Var);
                UASSERT_OBJ(varp && varp->name() == nodep->name() + "__Viftop", nodep,
                            "No __Viftop variable for interface array");
                return varp;
            }();
            // Expand the instance array into its elements
            expandCellArrayDimensions(nodep, ifaceVarp, nodep->rangep(), "", 0);
            if (ifaceVarp) {
                ifaceVarp->isIfaceArraySplit(true);
                // Until V3Width removes it, the whole array variable refers to the first
                // element, which is also used for accessing the parameters of the array
                AstCell* const firstp = VN_AS(nodep->nextp(), Cell);
                AstIfaceRefDType* const irefp
                    = VN_AS(ifaceVarp->subDTypep()->elemDTypep(), IfaceRefDType);
                irefp->cellp(firstp);
                irefp->cellName(firstp->name());
                m_ifaceInstCells.emplace(nodep->name(), firstp);
            }
            VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
            // The elements replaced the arrayed cell in place, so will be iterated next.
            return;
        }
        checkParamNotHierRecurse(nodep->paramsp());
        if (VN_IS(nodep->modp(), Iface)) m_ifaceInstCells.emplace(nodep->name(), nodep);
        visitCellOrClassRef(nodep, VN_IS(nodep->modp(), Iface));
    }
    void visit(AstIfaceRefDType* nodep) override {
        nodep->skipRefp()->user2SetOnce();
        if (nodep->ifacep()) visitCellOrClassRef(nodep, true);
    }
    void visit(AstClassRefDType* nodep) override {
        nodep->skipRefp()->user2SetOnce();
        checkParamNotHierRecurse(nodep->paramsp());
        visitCellOrClassRef(nodep, false);
    }
    void visit(AstClassOrPackageRef* nodep) override {
        // If it points to a typedef it is not really a class reference. That typedef will be
        // visited anyway (from its parent node), so even if it points to a parameterized class
        // type, the instance will be created.
        if (!VN_IS(nodep->classOrPackageNodep(), Typedef)) visitCellOrClassRef(nodep, false);
    }

    // Recurse into AstGenBlock as generate blocks aren't flattened until V3Begin::debeginAll,
    // well after V3Param runs
    static void gatherVars(AstNode* stmtsp, bool (*matchp)(const AstVar*), VarsByName& varsr) {
        for (AstNode* const nodep : VNList<AstNode>{stmtsp}) {
            if (AstVar* const varp = VN_CAST(nodep, Var)) {
                // emplace, not assign, so the first declaration of a name wins
                if (matchp(varp)) varsr.emplace(varp->name(), varp);
            } else if (AstGenBlock* const genp = VN_CAST(nodep, GenBlock)) {
                gatherVars(genp->itemsp(), matchp, varsr);
            }
        }
    }
    const VarsByName& modIfaceRefs() {
        if (!m_modIfaceRefsDone) {
            gatherVars(
                m_modp->stmtsp(), [](const AstVar* varp) { return varp->isIfaceRef(); },
                m_modIfaceRefs);
            m_modIfaceRefsDone = true;
        }
        return m_modIfaceRefs;
    }
    const VarsByName& ifaceParams(AstNodeModule* ifacep) {
        const auto pair = m_ifaceParams.emplace(ifacep, VarsByName{});
        if (pair.second) {
            gatherVars(
                ifacep->stmtsp(), [](const AstVar* varp) { return varp->isParam(); },
                pair.first->second);
        }
        return pair.first->second;
    }
    // Resolve a generic-interface 'ifacePort.member' Dot left unlinked by V3LinkDot, now that
    // ifacePort may have been specialized. Returns nullptr if still unresolvable
    AstNode* tryResolveGenericIfaceDot(AstDot* dotp) {
        AstParseRef* const lhsp = VN_CAST(dotp->lhsp(), ParseRef);
        AstParseRef* const rhsp = VN_CAST(dotp->rhsp(), ParseRef);
        if (!lhsp || !rhsp) return nullptr;
        // Always called from visit(AstVar) inside processWorkQ()'s VL_RESTORER(m_modp) scope
        if (VL_UNCOVERABLE(!m_modp)) return nullptr;

        const auto& refVars = modIfaceRefs();
        const auto ifaceVarIt = refVars.find(lhsp->name());
        // V3LinkDot only defers Dots whose lhs is a non-array iface-ref var, so this can't fail
        if (VL_UNCOVERABLE(ifaceVarIt == refVars.end())) return nullptr;
        AstVar* const ifaceVarp = ifaceVarIt->second;
        AstIfaceRefDType* const ifacerefp = VN_CAST(ifaceVarp->subDTypep(), IfaceRefDType);
        if (VL_UNCOVERABLE(!ifacerefp || !ifacerefp->ifacep())) return nullptr;

        const auto& ifaceVars = ifaceParams(ifacerefp->ifacep());
        const auto targetVarIt = ifaceVars.find(rhsp->name());
        if (targetVarIt == ifaceVars.end()) return nullptr;
        AstVar* const targetVarp = targetVarIt->second;
        // processWorkQ() visits interface cells first, so the interface is already constified
        if (VL_UNCOVERABLE(!VN_IS(targetVarp->valuep(), Const))) iterate(targetVarp);
        if (VL_UNCOVERABLE(!targetVarp->valuep() || !VN_IS(targetVarp->valuep(), Const))) {
            return nullptr;  // LCOV_EXCL_LINE
        }
        return targetVarp->valuep()->cloneTree(false);
    }
    void resolveGenericIfaceDotsIn(AstNode* nodep) {
        // Collect first: the deleteTree() below frees a node foreach() would still read from
        std::vector<AstDot*> dotps;
        nodep->foreach([&](AstDot* dotp) { dotps.push_back(dotp); });
        for (AstDot* const dotp : dotps) {
            if (AstNode* const newp = tryResolveGenericIfaceDot(dotp)) {
                dotp->replaceWith(newp);
                VL_DO_DANGLING(dotp->deleteTree(), dotp);
            }
        }
    }

    // Make sure all parameters are constantified
    void visit(AstVar* nodep) override {
        if (nodep->user2SetOnce()) return;  // Process once
        // Interface array port: split it into its elements
        if (nodep->isIfaceRef() && !nodep->isIfaceParent()
            && (VN_IS(nodep->subDTypep()->skipRefp(), UnpackArrayDType)
                || VN_IS(nodep->subDTypep()->skipRefp(), BracketArrayDType))) {
            // Also converts any C-style [N] dimensions, the ranges must be constant
            V3Width::widthParamsEdit(nodep->subDTypep());
            expandIfaceArrayPortDimensions(nodep, nodep->subDTypep(), "");
            nodep->isIfaceArraySplit(true);
            // A top port has no pin to relink the array element type, so specialize it here
            if (m_modp->isTop()) {
                iterate(ParamProcessor::arraySubDTypeDeepp(nodep->subDTypep()));
            }
        }
        // Build cache of interface port names as we encounter them
        if (nodep->isIfaceRef()) { m_ifacePortNames.insert(nodep->name()); }
        iterateChildren(nodep);
        if (nodep->isParam()) {
            checkParamNotHierRecurse(nodep->valuep(), nodep->varType() == VVarType::SPECPARAM);
            if (!nodep->valuep() && !VN_IS(m_modp, Class)) {
                nodep->v3error("Parameter without default value is never given value"
                               << " (IEEE 1800-2023 6.20.1): " << nodep->prettyNameQ());
            } else if (nodep->valuep()) {
                // Resolve now: a sibling cell's pin fold may need this before linkDotParamed
                resolveGenericIfaceDotsIn(nodep->valuep());
                // If the value expression contains a VarXRef to an interface
                // localparam whose value is not yet constant, defer constification
                // to avoid premature widthing with unresolved values (see
                // t_lparam_dep_iface tests).  When the referenced localparam is
                // already const, proceed normally so FUNCREFs with resolved iface
                // param args get folded.
                bool hasUnresolvedLparamXRef = false;
                nodep->valuep()->foreach([&](const AstVarXRef* xrefp) {
                    if (const AstVar* const varp = xrefp->varp()) {
                        if (varp->varType() == VVarType::LPARAM && !VN_IS(varp->valuep(), Const)) {
                            hasUnresolvedLparamXRef = true;
                        }
                    }
                });
                if (hasUnresolvedLparamXRef) return;
                // Defer if value has any unresolved Dot, or references a deferred lparam
                const bool hasDot = nodep->valuep()->exists([](AstDot*) { return true; });
                bool refsDeferred = false;
                if (!hasDot) {
                    const auto& deferredVarps = v3Global.rootp()->deferredParamVarps();
                    nodep->valuep()->foreach([&](const AstVarRef* refp) {
                        if (refsDeferred) return;
                        AstVar* const refVarp = refp->varp();
                        if (refVarp && refVarp->varType() == VVarType::LPARAM
                            && deferredVarps.count(refVarp)) {
                            refsDeferred = true;
                        }
                    });
                }
                if (hasDot || refsDeferred) {
                    v3Global.rootp()->pushDeferredParamVarp(nodep);
                    return;
                }
                m_processor.resolveDeferredDotsReachableFrom(nodep, m_modp);
                V3Const::constifyParamsEdit(nodep);
                cleanTwoStateParamValue(nodep);
            }
        }
    }
    void visit(AstParamTypeDType* nodep) override {
        iterateChildren(nodep);
        if (VN_IS(nodep->skipRefOrNullp(), VoidDType)) {
            nodep->v3error("Parameter type without default value is never given value"
                           << " (IEEE 1800-2023 6.20.1): " << nodep->prettyNameQ());
        }
    }
    // Make sure varrefs cause vars to constify before things above
    void visit(AstVarRef* nodep) override {
        // Might jump across functions, so beware if ever add a m_funcp
        if (nodep->varp()) iterate(nodep->varp());
    }
    bool ifaceParamReplace(AstVarXRef* nodep, AstNode* candsp) {
        for (AstNode* const candp : VNList<AstNode>{candsp}) {
            if (nodep->name() == candp->name()) {
                if (AstVar* const varp = VN_CAST(candp, Var)) {
                    UINFO(9, "Found interface parameter: " << varp);
                    // The interface may not have been visited yet (it is at a
                    // deeper level in the work queue), so its localparams may
                    // not be constified.  Eagerly constify here so that the
                    // caller's hasUnresolvedLparamXRef check sees a Const.
                    if (varp->isParam() && varp->valuep() && !VN_IS(varp->valuep(), Const)) {
                        V3Const::constifyParamsEdit(varp);
                        cleanTwoStateParamValue(varp);
                    }
                    nodep->varp(varp);
                    return true;
                } else if (const AstPin* const pinp = VN_CAST(candp, Pin)) {
                    UINFO(9, "Found interface parameter: " << pinp);
                    UASSERT_OBJ(pinp->exprp(), pinp, "Interface parameter pin missing expression");
                    nodep->replaceWith(pinp->exprp()->cloneTree(false));
                    VL_DO_DANGLING(pushDeletep(nodep), nodep);
                    return true;
                }
            }
        }
        return false;
    }

    void deparamIfaceCellNow(AstCell* cellp) {
        if (!cellp->paramsp()) return;
        if (!VN_IS(cellp->modp(), Iface)) return;
        AstNodeModule* const srcModp = cellp->modp();
        AstNodeModule* const newModp
            = m_processor.nodeDeparam(cellp, srcModp, m_modp, m_modp->someInstanceName());
        if (newModp && newModp != srcModp) {
            if (V3LinkDotIfaceCapture::enabled()) {
                m_processor.retargetIfaceRefs(m_modp, cellp->name());
            }
            specializeNestedIfaceCells(newModp);
        }
    }

    void visit(AstVarXRef* nodep) override {
        // Parameters of an interface array are accessed through its first element
        if (nodep->varp() && nodep->varp()->isParam()) {
            const auto it = m_ifaceInstCells.find(nodep->dotted());
            if (it != m_ifaceInstCells.end()) nodep->dotted(it->second->name());
        }
        // Check to see if the scope is just an interface because interfaces are special
        const string dotted = nodep->dotted();
        if (!dotted.empty() && nodep->varp() && nodep->varp()->isParam()) {
            const AstNode* backp = nodep;
            while ((backp = backp->backp())) {
                if (VN_IS(backp, NodeModule)) {
                    UINFO(9, "Hit module boundary, done looking for interface");
                    break;
                }
                if (const AstVar* const varp = VN_CAST(backp, Var)) {
                    if (!varp->isIfaceRef()) continue;
                    // Through all dimensions of an array
                    const AstIfaceRefDType* const ifacerefp
                        = VN_CAST(varp->subDTypep()->elemDTypep(), IfaceRefDType);
                    if (!ifacerefp) continue;
                    // Interfaces passed in on the port map have ifaces
                    if (const AstIface* const ifacep = ifacerefp->ifacep()) {
                        if (dotted == backp->name()) {
                            UINFO(9, "Iface matching scope:  " << ifacep);
                            if (ifaceParamReplace(nodep, ifacep->stmtsp())) {  //
                                return;
                            }
                        }
                    }
                    // Interfaces declared in this module have cells
                    else if (AstCell* const cellp = ifacerefp->cellp()) {
                        if (dotted == cellp->name()) {
                            UINFO(9, "Iface matching scope:  " << cellp);
                            deparamIfaceCellNow(cellp);
                            if (ifaceParamReplace(nodep, cellp->modp()->stmtsp())) {  //
                                return;
                            }
                        }
                    }
                }
            }
            // Fallback: a direct local interface instance ("inst.PARAM"), not reached via a port.
            const auto ifaceCellIt = m_ifaceInstCells.find(dotted);
            if (ifaceCellIt != m_ifaceInstCells.end()) {
                AstCell* const cellp = ifaceCellIt->second;
                deparamIfaceCellNow(cellp);
                ifaceParamReplace(nodep, cellp->modp()->stmtsp());
            }
        }
    }

    void visit(AstDot* nodep) override {
        iterate(nodep->lhsp());
        // Check if it is a reference to a field of a parameterized class.
        // If so, the RHS should be updated, when the LHS is replaced
        // by a class with actual parameter values.
        const AstClass* lhsClassp = nullptr;
        const AstClassOrPackageRef* const classRefp = VN_CAST(nodep->lhsp(), ClassOrPackageRef);
        if (classRefp) lhsClassp = VN_CAST(classRefp->classOrPackageSkipp(), Class);
        AstNode* rhsDefp = nullptr;
        AstClassOrPackageRef* const rhsp = VN_CAST(nodep->rhsp(), ClassOrPackageRef);
        if (rhsp) rhsDefp = rhsp->classOrPackageNodep();
        if (lhsClassp && rhsDefp) {
            m_state.m_dots.push_back(nodep);
            // No need to iterate into rhsp, because there should be nothing to do
        } else {
            iterate(nodep->rhsp());
        }
    }

    void visit(AstUnlinkedRef* nodep) override {
        AstVarXRef* const varxrefp = VN_CAST(nodep->refp(), VarXRef);
        AstNodeFTaskRef* const taskrefp = VN_CAST(nodep->refp(), NodeFTaskRef);
        AstEnumItemRef* const enumrefp = VN_CAST(nodep->refp(), EnumItemRef);
        if (varxrefp) {
            m_unlinkedTxt = varxrefp->dotted();
        } else if (taskrefp) {
            m_unlinkedTxt = taskrefp->dotted();
        } else if (enumrefp) {
            m_unlinkedTxt = enumrefp->dotted();
        } else {
            nodep->v3fatalSrc("Unexpected AstUnlinkedRef node");
            return;
        }
        iterate(nodep->cellrefp());

        if (varxrefp) {
            varxrefp->dotted(m_unlinkedTxt);
        } else if (taskrefp) {
            taskrefp->dotted(m_unlinkedTxt);
        } else {
            enumrefp->dotted(m_unlinkedTxt);
        }
        nodep->replaceWith(nodep->refp()->unlinkFrBack());
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }
    void visit(AstCellArrayRef* nodep) override {
        // Multi-dim iface arrays chain multiple selps via nextp(); constify each in place.
        for (AstNode* const sp : nodep->selpList()) { V3Const::constifyParamsEdit(sp); }
        std::vector<int> indices;
        for (AstNode* const sp : nodep->selpList()) {
            const AstConst* const constp = VN_CAST(sp, Const);
            if (!constp) {
                nodep->v3error("Could not expand constant selection inside dotted reference: "
                               << sp->prettyNameQ());
                return;
            }
            indices.push_back(constp->toSInt());
        }
        // Nested iface-array ports may carry a __Viftop suffix that's not in m_unlinkedTxt.
        const string viftopSuffix = "__Viftop";
        const string baseName
            = VString::endsWith(nodep->name(), viftopSuffix)
                  ? nodep->name().substr(0, nodep->name().size() - viftopSuffix.size())
                  : nodep->name();
        const string placeholder = "__BRA__??__KET__";
        size_t pos = m_unlinkedTxt.find(baseName + placeholder);
        // An AstCellArrayRef for an iface-array pin expr (e.g. l1(l2.l1[0])) is visited
        // outside AstUnlinkedRef, so m_unlinkedTxt has no placeholder; V3LinkDot resolves later.
        if (pos == string::npos) {
            UINFO(9, "Skipping unlinked text replacement for " << nodep);
            return;
        }
        pos += baseName.length();
        for (int idx : indices) {
            const string replacement = "__BRA__" + AstNode::encodeNumber(idx) + "__KET__";
            if (m_unlinkedTxt.compare(pos, placeholder.length(), placeholder) != 0) {
                nodep->v3fatalSrc(  // LCOV_EXCL_LINE
                    "Expected placeholder at position in multi-dim iface dotted reference");
                return;
            }
            m_unlinkedTxt.replace(pos, placeholder.length(), replacement);
            pos += replacement.length();
        }
    }

    // Generate Statements

    // Traverse a generate condition (if/case expression, for init/cond/inc).
    //
    // m_cellps assumes a queued ref outlives the drain loop, which holds elsewhere
    // because deletion is deferred.  A generate condition doesn't defer and folds
    // immediately, so we can't queue. Anything queued here would be left dangling.
    // Refs in the surviving arm are queued when it is recursed.
    void iterateGenerateCond(AstNode* nodep) {
        VL_RESTORER(m_inGenerateCond);
        m_inGenerateCond = true;
        iterateAndNextNull(nodep);
        // The condition may reference deferred lparams whose Dots are still pending.
        m_processor.resolveDeferredDotsReachableFrom(nodep, m_modp);
    }

    void visit(AstGenIf* nodep) override {
        UINFO(9, "  GENIF " << nodep);
        iterateGenerateCond(nodep->condp());
        checkParamNotHierRecurse(nodep->condp());
        // We suppress errors when widthing params since short-circuiting in
        // the conditional evaluation may mean these error can never occur. We
        // then make sure that short-circuiting is used by constifyParamsEdit.
        V3Width::widthGenerateParamsEdit(nodep);  // Param typed widthing will
                                                  // NOT recurse the body.
        V3Const::constifyGenerateParamsEdit(nodep->condp());  // condp may change
        if (const AstConst* const constp = VN_CAST(nodep->condp(), Const)) {
            if (AstNode* const keepp = (constp->isZero() ? nodep->elsesp() : nodep->thensp())) {
                keepp->unlinkFrBackWithNext();
                nodep->replaceWith(keepp);
            } else {
                nodep->unlinkFrBack();
            }
            VL_DO_DANGLING(nodep->deleteTree(), nodep);
            // Normal edit rules will now recurse the replacement
        } else {
            nodep->condp()->v3error("Generate If condition must evaluate to constant");
        }
    }

    void visit(AstGenBlock* nodep) override {
        // Parameter substitution for generated for loops.
        // TODO Unlike generated IF, we don't have to worry about short-circuiting the
        // conditional expression, since this is currently restricted to simple
        // comparisons. If we ever do move to more generic constant expressions, such code
        // will be needed here.
        if (AstGenFor* const forp = nodep->genforp()) {
            // We should have a GENFOR under here.  We will be replacing the begin,
            // so process here rather than at the generate to avoid iteration problems
            UINFO(9, "  BEGIN " << nodep);
            UINFO(9, "  GENFOR " << forp);
            // Visit child nodes before unrolling
            iterateGenerateCond(forp->initsp());
            iterateGenerateCond(forp->condp());
            iterateGenerateCond(forp->incsp());
            V3Width::widthParamsEdit(forp);  // Param typed widthing will NOT recurse the body
            // Outer wrapper around generate used to hold genvar, and to ensure genvar
            // doesn't conflict in V3LinkDot resolution with other genvars
            // Now though we need to change BEGIN("zzz", GENFOR(...)) to
            // a BEGIN("zzz__BRA__{loop#}__KET__")
            const string beginName = nodep->name();
            // Leave the original Begin, as need a container for the (possible) GENVAR
            // Note m_unroller will replace some AstVarRef's to the loop variable with constants
            // Don't remove any deleted nodes in m_unroller until whole process finishes,
            // as some AstXRefs may still point to old nodes.
            // Unroll after the begin, so the blocks it makes go there, and the begin is no
            // longer special
            nodep->addNextHere(forp->unlinkFrBack());
            VL_DO_DANGLING(m_unroller.unroll(forp, beginName), forp);
        } else {
            VL_RESTORER_COPY(m_generateHierName);
            m_generateHierName += "." + nodep->prettyName();
            iterateDefParams(nodep->itemsp());
            iterateChildren(nodep);
        }
    }
    void visit(AstGenFor* nodep) override {  // LCOV_EXCL_LINE
        nodep->v3fatalSrc("GENFOR should have been wrapped in BEGIN");
    }
    void visit(AstDefParam* nodep) override {
        // The parameters of this instance of the module are known, and the generate blocks
        // above expanded, so nodeDeparam can give the value (IEEE 1800-2023 23.10.1)
        checkParamNotHierRecurse(nodep->rhsp());
        const AstVarXRef* const targetp = VN_AS(nodep->targetp(), VarXRef);
        const string instanceName
            = m_modp->someInstanceName() + m_generateHierName + "." + targetp->dotted();
        m_processor.defparamValue(defparamPath(instanceName) + "." + targetp->name(),
                                  nodep->rhsp()->unlinkFrBack());
        VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
    }
    void visit(AstGenCase* nodep) override {
        UINFO(9, "  GENCASE " << nodep);
        bool hit = false;
        AstNode* keepp = nullptr;
        iterateGenerateCond(nodep->exprp());
        V3Case::caseLint(nodep);
        // Case-item expressions must also be linked before widthing the case.
        for (AstGenCaseItem* const itemp : nodep->itemspList()) {
            for (AstNode* const ep : itemp->condspList()) {
                m_processor.resolveDeferredDotsReachableFrom(ep, m_modp);
            }
        }
        V3Width::widthParamsEdit(nodep);  // Param typed widthing will NOT recurse the
                                          // body, don't trigger errors yet.
        V3Const::constifyParamsEdit(nodep->exprp());  // exprp may change
        const AstConst* const exprp = VN_AS(nodep->exprp(), Const);
        // Constify
        for (AstGenCaseItem* const itemp : nodep->itemspList()) {
            for (AstNode* const ep : itemp->condspList()) {
                iterateGenerateCond(ep);
                VL_DO_DANGLING(V3Const::constifyParamsEdit(ep), ep);  // ep may change
            }
        }
        // Item match
        for (AstGenCaseItem* const itemp : nodep->itemspList()) {
            if (!itemp->isDefault()) {
                for (AstNode* const ep : itemp->condspList()) {
                    if (const AstConst* const ccondp = VN_CAST(ep, Const)) {
                        V3Number match{nodep, 1};
                        match.opCaseEq(ccondp->num(), exprp->num());
                        if (!hit && match.isNeqZero()) {
                            hit = true;
                            keepp = itemp->itemsp();
                        }
                    } else {
                        itemp->v3error("Generate Case item does not evaluate to constant");
                    }
                }
            }
        }
        // Else default match
        for (AstGenCaseItem* const itemp : nodep->itemspList()) {
            if (itemp->isDefault()) {
                if (!hit) {
                    hit = true;
                    keepp = itemp->itemsp();
                }
            }
        }
        // Replace
        if (keepp) {
            keepp->unlinkFrBackWithNext();
            nodep->replaceWith(keepp);
        } else {
            nodep->unlinkFrBack();
        }
        VL_DO_DANGLING(nodep->deleteTree(), nodep);
    }

    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit ParamVisitor(ParamState& state, AstNetlist* netlistp)
        : m_state{state}
        , m_processor{netlistp} {

        // Roots become specializations before their bodies are elaborated.
        m_processor.cloneRoots(netlistp);
        // Relies on modules already being in top-down-order
        iterate(netlistp);
    }
    ~ParamVisitor() override = default;
    ParamProcessor& processor() { return m_processor; }
    VL_UNCOPYABLE(ParamVisitor);
};

//######################################################################
// Process top handler

class ParamTop final : VNDeleter {
    // NODE STATE
    // AstNodeModule::user1 -> bool: already fixed level (temporary)

    // STATE
    ParamState m_state;  // Common state

    // METHODS

    void relinkDots() {
        // RHSs of AstDots need a relink when LHS is a parameterized class reference
        for (AstDot* const dotp : m_state.m_dots) {
            const AstClassOrPackageRef* const classRefp = VN_AS(dotp->lhsp(), ClassOrPackageRef);
            const AstClass* const lhsClassp = VN_AS(classRefp->classOrPackageSkipp(), Class);
            AstClassOrPackageRef* const rhsp = VN_AS(dotp->rhsp(), ClassOrPackageRef);
            for (AstNode* const itemp : lhsClassp->memberspList()) {
                if (itemp->name() == rhsp->name()) {
                    rhsp->classOrPackageNodep(itemp);
                    break;
                }
            }
        }
    }

    static bool needsHierRelink(AstNetlist* rootp, AstNode* refp, AstNode* targetp) {
        if (!targetp) return false;
        const AstNodeModule* ownerp = rootp->containingModule(targetp);
        // A class nested in a module belongs to that module's specialization
        while (VN_IS(ownerp, Class) && ownerp->aboveLoopp()) {
            ownerp = rootp->containingModule(ownerp->aboveLoopp());
        }
        if (!ownerp || !ownerp->dead() || !ownerp->parameterizedTemplate()) return false;
        const AstNodeModule* const refOwnerp = rootp->containingModule(refp);
        return !refOwnerp || !refOwnerp->dead();
    }

    void fixLevel(AstNodeModule* modp) {
        // Fix up level of module, based on who instantiates it
        if (modp->user1SetOnce()) return;  // Already fixed
        if (m_state.m_parentps[modp].empty()) return;  // Leave top levels alone
        int maxParentLevel = 0;
        for (AstNodeModule* parentp : m_state.m_parentps[modp]) {
            fixLevel(parentp);  // Ensure parent level is correct
            maxParentLevel = std::max(maxParentLevel, parentp->level());
        }
        if (modp->level() <= maxParentLevel) modp->level(maxParentLevel + 1);
        // Not correct fixup of depth(), as it should be mininum.  But depth() is unused
        // past V3LinkParse, so just do something sane in case this code doesn't get updated
        modp->depth(modp->level());
    }

    void resortNetlistModules(AstNetlist* netlistp) {
        // Re-sort module list to be in topological order and fix-up incorrect levels. We need to
        // do this globally at the end due to the presence of recursive modules, which might be
        // expanded in orders that reuse earlier specializations later at a lower level.
        // Gather modules
        std::vector<AstNodeModule*> modps;
        for (AstNodeModule* const modp : netlistp->modulespList()) {
            modp->unlinkFrBack();
            modps.push_back(modp);
        }

        // Fix-up levels
        const VNUser1InUse user1InUse;
        for (AstNodeModule* const modp : modps) fixLevel(modp);

        // Sort by level, retired module templates last
        const auto retired = [](const AstNodeModule* modp) {
            return modp->dead() && modp->parameterizedTemplate();
        };
        std::stable_sort(modps.begin(), modps.end(),
                         [&](const AstNodeModule* ap, const AstNodeModule* bp) {
                             if (retired(ap) != retired(bp)) return retired(bp);
                             return ap->level() < bp->level();
                         });

        // Re-insert modules
        for (AstNodeModule* const modp : modps) netlistp->addModulesp(modp);
    }

public:
    // CONSTRUCTORS
    explicit ParamTop(AstNetlist* netlistp) {
        // Generate if/case folding deletes the losing alternatives, so unlink every reference
        // that may point into one before any is deleted. V3LinkDot relinks them after.
        netlistp->foreach([](AstNodeExpr* nodep) {
            if (AstVarXRef* const refp = VN_CAST(nodep, VarXRef)) {
                if (refp->containsGenBlock()) refp->varp(nullptr);
            } else if (AstNodeFTaskRef* const refp = VN_CAST(nodep, NodeFTaskRef)) {
                if (refp->containsGenBlock()) refp->taskp(nullptr);
            } else if (AstEnumItemRef* const refp = VN_CAST(nodep, EnumItemRef)) {
                if (refp->containsGenBlock()) refp->itemp(nullptr);
            }
        });
        // Discard anything bound into a missing module, so it is not elaborated
        for (AstNodeModule* const modp : netlistp->modulespList()) {
            if (!VN_IS(modp, NotFoundModule) || !modp->stmtsp()) continue;
            AstNode* const stmtsp = modp->stmtsp()->unlinkFrBackWithNext();
            VL_DO_DANGLING(pushDeletep(stmtsp), stmtsp);
        }
        // Relies on modules already being in top-down-order
        ParamVisitor paramVisitor{m_state /*ref*/, netlistp};

        // Mark classes which cannot be removed because they are still referenced
        const ClassRefUnlinkerVisitor classUnlinkerVisitor{netlistp};

        VMemberMap& memberMap = paramVisitor.processor().memberMap();
        netlistp->foreach([&memberMap](AstNodeFTaskRef* ftaskrefp) {
            AstNodeFTask* ftaskp = ftaskrefp->taskp();
            if (!ftaskp || !ftaskp->classMethod()) return;
            // Find the nearest containing (ancestor) class for a node.
            // Uses aboveLoopp() which correctly skips sibling links
            // (e.g. covergroup classes) to find the true parent.
            const auto ancestorClassOf = [](AstNode* startp) -> AstClass* {
                for (AstNode* np = startp->aboveLoopp(); np; np = np->aboveLoopp()) {
                    if (AstClass* const cp = VN_CAST(np, Class)) return cp;
                }
                return nullptr;
            };
            AstClass* refClassp = ancestorClassOf(ftaskrefp);
            if (refClassp == ftaskrefp->classOrPackagep())
                return;  // task is in the same class as reference
            AstClass* classp = ancestorClassOf(ftaskp);
            UASSERT_OBJ(classp, ftaskrefp, "Class method has no class above it");
            // If the FUNCREF and its task are both in the same (clone) class but
            // classOrPackagep still points to the old template, just retarget it
            if (refClassp && refClassp == classp && ftaskrefp->classOrPackagep()
                && ftaskrefp->classOrPackagep() != refClassp) {
                ftaskrefp->classOrPackagep(refClassp);
                return;
            }
            // A call to a class template's method uses its default clone
            if (AstNodeFTask* const newp = defaultCloneMember(memberMap, ftaskp)) {
                ftaskrefp->taskp(newp);
                ftaskrefp->classOrPackagep(VN_AS(newp->aboveLoopp(), Class));
            }
        });

        const ParamClassRefDTypeRelinkVisitor paramClassDTypeRelinkVisitor{
            netlistp, paramVisitor.processor()};

        relinkDots();

        // Retire every definition; only specializations reach later passes.
        paramVisitor.processor().retireSourceModules(netlistp);

        resortNetlistModules(netlistp);

        // For occasional debug only; this will upset VL_LEAK_CHECKS
        // V3Global::dumpCheckGlobalTree("param-predel", 0, dumpTreeEitherLevel() >= 9);

        // Remove class templates; every use elaborated a specialization.
        // Unlike modules, which we keep around and mark dead() for later V3Dead
        std::unordered_set<AstClass*> removedClassps;
        for (AstClass* const classp : m_state.m_paramClasses) {
            // If there was an error, don't remove classes as they might
            // have remained referenced, and  will crash in V3Broken or
            // other locations. This is fine, we will abort imminently.
            // Mark them dead so their default clone keeps the name.
            if (V3Error::errorCount()) {
                classp->dead(true);
                continue;
            }
            removedClassps.emplace(classp);
            VL_DO_DANGLING(pushDeletep(classp->unlinkFrBack()), classp);
        }
        // Remove references to defaulted classes
        // Reuse user3 to mark all nodes being deleted
        AstNode::user3ClearTree();
        for (AstClass* classp : removedClassps) {
            classp->foreach([](AstNode* const nodep) { nodep->user3(true); });
        }
        // Drop stale hierarchical bindings before handing the live design to LinkDot.
        netlistp->clearContainingModules();
        netlistp->foreach([netlistp](AstNode* const nodep) {
            // LinkDot resolves dotted names against the selected instance in the next pass.
            if (AstVarXRef* const refp = VN_CAST(nodep, VarXRef)) {
                if (needsHierRelink(netlistp, refp, refp->varp())) refp->varp(nullptr);
            } else if (AstNodeFTaskRef* const refp = VN_CAST(nodep, NodeFTaskRef)) {
                if (!refp->dotted().empty() && needsHierRelink(netlistp, refp, refp->taskp())) {
                    refp->taskp(nullptr);
                    refp->classOrPackagep(nullptr);
                }
            } else if (AstEnumItemRef* const refp = VN_CAST(nodep, EnumItemRef)) {
                if (!refp->dotted().empty() && needsHierRelink(netlistp, refp, refp->itemp()))
                    refp->itemp(nullptr);
            } else if (AstModportVarRef* const refp = VN_CAST(nodep, ModportVarRef)) {
                if (needsHierRelink(netlistp, refp, refp->varp())) refp->varp(nullptr);
            }
            nodep->foreachLink([&](AstNode** const linkpp, const char* namep) {
                if (*linkpp && (*linkpp)->user3()) {
                    UINFO(9, "clear   link " << namep << " on " << nodep);
                    *linkpp = nullptr;
                    UINFO(9, "cleared link " << namep << " on " << nodep);
                }
            });
        });
    }
    ~ParamTop() = default;
    VL_UNCOPYABLE(ParamTop);
};

//######################################################################
// Param class functions

void V3Param::param(AstNetlist* rootp) {
    UINFO(2, __FUNCTION__ << ":");
    rootp->clearDeferredParamVarps();  // Defensive: drop any stragglers from a prior invocation

    if (dumpTreeEitherLevel() >= 9) V3LinkDotIfaceCapture::dumpEntries("before V3Param");
    { ParamTop{rootp}; }
    // The memo is only good while parameterizing, and the tree moves after.
    rootp->clearContainingModules();
    if (dumpTreeEitherLevel() >= 9) V3LinkDotIfaceCapture::dumpEntries("after V3Param");

    V3Global::dumpCheckGlobalTree("param", 0, dumpTreeEitherLevel() >= 3);
}

void V3Param::finalizeDeferredParams(AstNetlist* rootp) {
    // Constify params whose Dot RHS was resolved by V3LinkDot::linkDotParamed.
    for (AstVar* const varp : rootp->deferredParamVarps()) {
        if (varp->valuep() && !VN_IS(varp->valuep(), Const)) V3Const::constifyParamsEdit(varp);
        cleanTwoStateParamValue(varp);
    }
    rootp->clearDeferredParamVarps();
}

void V3Param::checkTemplateIsolation(AstNetlist* rootp) {
    const VNUser1InUse user1InUse;  // Marks nodes owned by original modules
    for (AstNodeModule* const modp : rootp->modulespList()) {
        if (!modp->parameterizedTemplate()) continue;
        modp->foreach([](AstNode* nodep) { nodep->user1(true); });
    }
    const auto checkNode = [](AstNode* nodep) {
        const auto check = [nodep](const AstNode* targetp, const char* field) {
            UASSERT_OBJ(!targetp || !targetp->user1(), nodep,
                        "Live " << field << " points into an original module: " << targetp);
        };
        check(nodep->dtypep(), "dtypep");
        nodep->foreachLink([&](AstNode** linkpp, const char* field) { check(*linkpp, field); });
    };
    UASSERT_OBJ(!rootp->topModulep() || !rootp->topModulep()->user1(), rootp,
                "Original module used as top");
    for (AstNodeModule* const modp : rootp->modulespList()) {
        if (!modp->dead()) modp->foreach(checkNode);
    }
    if (rootp->filesp()) rootp->filesp()->foreachAndNext(checkNode);
    if (rootp->miscsp()) rootp->miscsp()->foreachAndNext(checkNode);
}
