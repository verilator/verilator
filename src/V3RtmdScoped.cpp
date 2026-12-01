// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Finish the run time model descriptors (RTMD) after V3Scope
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
// V3RtmdScoped's Transformations:
//
// After V3Scope, walks the descriptor tree built by V3Rtmd from the root, to know the
// hierarchical path of each variable. Variables of instances not traced, or turned off by control
// directives, are no longer traced. The references of variables not traced are cleared, so they
// are described without a value. Constants (variables with a value, e.g. parameters) instead
// reference the constant pool entry of the value, so the constant needs no storage in the model.
//
// Resolves the arguments of $dumpvars to the descriptors of the levels and variables they name,
// searching from the level of the call in each instance, then upwards (IEEE 1800-2023 23.8).
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3ConstPool.h"
#include "V3Control.h"
#include "V3Rtmd.h"
#include "V3Stats.h"

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Post V3Scope Rtmd transformations

class RtmdScoped final : public VNVisitor {
    // STATE
    std::string m_path;  // Trace path of the level being visited
    const AstRtmdInstance* m_instancep = nullptr;  // Instance naming the level that follows it
    VDouble0 m_statDropped;  // Statistic tracking

    // VISITORS
    void visit(AstRtmdInstance* nodep) override {  //
        m_instancep = nodep;
    }
    void visit(AstRtmdHier* nodep) override {
        VL_RESTORER_COPY(m_path);
        // The ROOTIO level is not part of the path
        if (nodep->kind() != VRtmdHierKind::ROOTIO) {
            m_path += (m_instancep ? m_instancep->name() : nodep->name()) + ".";
        }
        m_instancep = nullptr;
        iterateChildren(nodep);
    }
    void visit(AstRtmdVar* nodep) override {
        // Nothing to do if the value is not accessible
        AstVarRef* const refp = nodep->refp();
        if (!refp) return;
        // Not traced if its instance is not, or the control directives turn it off
        if (!nodep->vscp()->isTrace() || !V3Control::getScopeTraceOn(m_path + nodep->name())) {
            nodep->traced(false);
        }
        // If the value is not needed at runtime, drop the reference
        if (!nodep->needsRuntimeAccess()) {
            ++m_statDropped;
            VL_DO_DANGLING(pushDeletep(refp->unlinkFrBack()), refp);
            return;
        }
        // A constant (e.g. parameter) would otherwise need storage only for this reference, so
        // read the value from the constant pool instead
        AstNodeExpr* const valuep = VN_AS(nodep->varp()->valuep(), NodeExpr);
        if (valuep && valuep->isConstantTree()) {
            refp->replaceWith(V3ConstPool::find(valuep));
            VL_DO_DANGLING(pushDeletep(refp), refp);
        }
    }
    // Interface references and partitions hold no variables of this model
    void visit(AstNode*) override {}

    // CONSTRUCTORS
    explicit RtmdScoped(AstNetlist* netlistp) {
        AstTopScope* const topScopep = netlistp->topScopep();
        AstRtmdHier* const rootp = topScopep->rtmdp();
        UASSERT_OBJ(rootp, netlistp, "Top scope has no run time model descriptor");
        // The root level is not part of the path, so iterate its children
        iterateChildren(rootp);
    }
    ~RtmdScoped() override {
        V3Stats::addStat("Rtmd, dropped variables post scope", m_statDropped);
    }

public:
    static void apply(AstNetlist* netlistp) { RtmdScoped{netlistp}; }
};

//######################################################################
// Resolve $dumpvars arguments to descriptors

class RtmdDumpVarsVisitor final : public VNVisitor {
    // NODE STATE
    //  AstRtmdHier::user1p()  // AstRtmdHier*; The level it is in
    //  AstRtmdHier::user2p()  // AstRtmdInstance*; The Instance naming it, if an instance level
    const VNUser1InUse m_user1InUse;
    const VNUser2InUse m_user2InUse;

    // TYPES
    using ItemMap = std::unordered_map<std::string, AstNodeRtmdItem*>;

    // STATE
    AstRtmdHier* const m_rootp;  // The root level
    AstRtmdHier* m_levelp = nullptr;  // The level being visited
    AstRtmdInstance* m_instancep = nullptr;  // Instance naming the level that follows it
    AstScope* m_scopep = nullptr;  // The scope being visited
    // The levels of the descriptor of m_scopep's module in preorder, once needed
    std::vector<AstRtmdHier*> m_moduleLevelps;
    std::unordered_map<const AstRtmdHier*, ItemMap> m_items;  // Items of the levels searched

    // METHODS
    // Add the items directly within 'levelp' to 'items' by name
    static void addItems(AstRtmdHier* levelp, ItemMap& items) {
        for (AstNodeRtmdItem* itemp = levelp->itemsp(); itemp;
             itemp = VN_AS(itemp->nextp(), NodeRtmdItem)) {
            if (VN_IS(itemp, RtmdInstance)) {
                items.emplace(itemp->name(), VN_AS(itemp->nextp(), RtmdHier));
            } else if (AstRtmdHier* const subp = VN_CAST(itemp, RtmdHier)) {
                if (subp->user2p()) continue;  // Named by its Instance
                // The primary inputs and outputs are in the root level
                if (subp->kind() == VRtmdHierKind::ROOTIO) {
                    addItems(subp, items);
                } else {
                    items.emplace(subp->name(), subp);
                }
            } else {
                items.emplace(itemp->name(), itemp);
            }
        }
    }
    // The name of 'namep' in the descriptors, without indices
    static std::string baseName(const AstRtmdRefName* namep) {
        return AstNode::prettyName(VName::dehash(namep->name()));
    }
    // The name of 'namep' in the descriptors, e.g. 'gen[1]'
    static std::string fullName(const AstRtmdRefName* namep) {
        std::string name = baseName(namep);
        for (const AstNodeExpr* const indexp : VNList<AstNodeExpr>{namep->indicesp()}) {
            const AstConst* const constp = VN_CAST(indexp, Const);
            name += "[" + (constp ? cvtToStr(constp->toSInt()) : "?") + "]";
        }
        return name;
    }
    // The item 'namep' names directly within 'levelp', or nullptr
    AstNodeRtmdItem* findItem(AstRtmdHier* levelp, const AstRtmdRefName* namep) {
        const auto pair = m_items.emplace(levelp, ItemMap{});
        ItemMap& items = pair.first->second;
        if (pair.second) addItems(levelp, items);
        const auto fullIt = items.find(fullName(namep));
        if (fullIt != items.end()) return fullIt->second;
        // An element of a variable is described by the variable
        const auto baseIt = items.find(baseName(namep));
        return baseIt == items.end() ? nullptr : VN_CAST(baseIt->second, RtmdVar);
    }
    // Whether the level is named 'name': by its instance or module name for an instance, else by
    // its own name
    static bool levelNamed(const AstRtmdHier* levelp, const std::string& name) {
        if (const AstNode* const instp = levelp->user2p()) {
            return instp->name() == name || levelp->name() == name;
        }
        return levelp->kind() != VRtmdHierKind::ROOT && levelp->name() == name;
    }
    // Add the levels of a module's descriptor, excluding those of its instances, in preorder
    void addModuleLevels(AstRtmdHier* levelp) {
        m_moduleLevelps.push_back(levelp);
        for (AstNode* itemp = levelp->itemsp(); itemp; itemp = itemp->nextp()) {
            AstRtmdHier* const subp = VN_CAST(itemp, RtmdHier);
            if (subp && !subp->user2p()) addModuleLevels(subp);
        }
    }
    // The members of a struct or union, or nullptr
    static AstRtmdMember* membersOf(const AstNodeRtmdDataType* dtp) {
        if (const AstRtmdDTPackedStruct* const sp = VN_CAST(dtp, RtmdDTPackedStruct)) {
            return sp->membersp();
        }
        if (const AstRtmdDTPackedUnion* const sp = VN_CAST(dtp, RtmdDTPackedUnion)) {
            return sp->membersp();
        }
        const AstRtmdDTUnpackedStruct* const sp = VN_CAST(dtp, RtmdDTUnpackedStruct);
        return sp ? sp->membersp() : nullptr;
    }
    // Add to 'refp' the element of 'varp' selected by the indices of 'namep' and the components
    // after it, returning the component that selects nothing, or nullptr. A packed value is
    // dumped whole, so selects within it are only checked.
    static const AstRtmdRefName* selectElement(AstRtmdRef* refp, const AstRtmdVar* varp,
                                               const AstRtmdRefName* namep) {
        const AstNodeRtmdDataType* dtp = varp->typeDescp()->rtmddtp();
        while (true) {
            for (AstNodeExpr* const indexp : VNList<AstNodeExpr>{namep->indicesp()}) {
                if (const AstRtmdDTUnpackedArray* const ap = VN_CAST(dtp, RtmdDTUnpackedArray)) {
                    refp->addSelsp(indexp->unlinkFrBack());
                    dtp = ap->elemRtmddtp();
                } else if (const AstRtmdDTPackedArray* const ap
                           = VN_CAST(dtp, RtmdDTPackedArray)) {
                    dtp = ap->elemRtmddtp();
                } else if (!dtp || VN_IS(dtp, RtmdDTUnpackedStruct)) {
                    return namep;
                } else {
                    dtp = nullptr;  // A bit
                }
            }
            if (!namep->nextp()) return nullptr;
            namep = VN_AS(namep->nextp(), RtmdRefName);
            uint32_t index = 0;
            const AstRtmdMember* memberp = membersOf(dtp);
            while (memberp && memberp->name() != baseName(namep)) {
                memberp = VN_AS(memberp->nextp(), RtmdMember);
                ++index;
            }
            if (!memberp) return namep;
            if (VN_IS(dtp, RtmdDTUnpackedStruct)) {
                refp->addSelsp(new AstConst{namep->fileline(), index});
            }
            dtp = memberp->rtmddtp();
        }
    }
    // The descriptor named by 'refp' in m_scopep, or nullptr after an error
    AstNodeRtmdItem* resolve(AstRtmdRef* refp) {
        const AstRtmdRefName* namep = refp->namesp();
        AstNodeRtmdItem* itemp = nullptr;
        if (namep->name() == "$root") {
            itemp = m_rootp;
        } else {
            if (m_moduleLevelps.empty()) addModuleLevels(m_scopep->rtmdp());
            // Within the level of the call, else upwards, the first item, or level, so named
            for (AstRtmdHier* levelp = m_moduleLevelps.at(refp->callerLevel()); levelp && !itemp;
                 levelp = VN_AS(levelp->user1p(), RtmdHier)) {
                itemp = findItem(levelp, namep);
                if (!itemp && levelNamed(levelp, fullName(namep))) itemp = levelp;
            }
        }
        // Then each further component within the level found so far
        while (itemp) {
            if (VN_IS(itemp, RtmdPartition)) {
                namep->v3warn(E_UNSUPPORTED,
                              "Unsupported: $dumpvars argument in hierarchical block "
                                  << namep->prettyNameQ());
                return nullptr;
            }
            if (const AstRtmdVar* const varp = VN_CAST(itemp, RtmdVar)) {
                const AstRtmdRefName* const badp = selectElement(refp, varp, namep);
                if (!badp) return itemp;
                namep = badp;
                break;
            }
            if (!namep->nextp()) return itemp;
            namep = VN_AS(namep->nextp(), RtmdRefName);
            const AstRtmdIfaceRef* const ifaceRefp = VN_CAST(itemp, RtmdIfaceRef);
            itemp = findItem(ifaceRefp ? ifaceRefp->ifaceRtmdp() : VN_AS(itemp, RtmdHier), namep);
        }
        namep->v3error("Can't find scope or traceable variable '" << fullName(namep)
                                                                  << "' in $dumpvars argument");
        return nullptr;
    }

    // VISITORS - descriptors
    void visit(AstRtmdInstance* nodep) override {  //
        m_instancep = nodep;
    }
    void visit(AstRtmdHier* nodep) override {
        nodep->user1p(m_levelp);
        nodep->user2p(m_instancep);
        m_instancep = nullptr;
        VL_RESTORER(m_levelp);
        m_levelp = nodep;
        iterateChildren(nodep);
    }
    void visit(AstNodeRtmdItem*) override {}

    // VISITORS - design
    void visit(AstTopScope* nodep) override { iterate(nodep->scopep()); }
    void visit(AstScope* nodep) override {
        VL_RESTORER(m_scopep);
        VL_RESTORER_CLEAR(m_moduleLevelps);
        m_scopep = nodep;
        iterateChildren(nodep);
        nodep->rtmdp(nullptr);
    }
    void visit(AstDumpCtl* nodep) override {
        if (!nodep->scopesp()) return;
        // A class has no descriptor per instance of the module declaring it
        if (!m_scopep->rtmdp()) {
            nodep->scopesp()->v3warn(E_UNSUPPORTED, "Unsupported: $dumpvars arguments in a class");
            pushDeletep(nodep->scopesp()->unlinkFrBackWithNext());
            return;
        }
        for (AstRtmdRef* const refp : VNList<AstRtmdRef>{nodep->scopesp()}) {
            AstNodeRtmdItem* const itemp = resolve(refp);
            if (!itemp) {
                VL_DO_DANGLING(pushDeletep(refp->unlinkFrBack()), refp);
                continue;
            }
            refp->itemp(itemp);
            pushDeletep(refp->namesp()->unlinkFrBackWithNext());
        }
    }
    void visit(AstNodeExpr*) override {}
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

    // CONSTRUCTORS
    explicit RtmdDumpVarsVisitor(AstNetlist* netlistp)
        : m_rootp{netlistp->topScopep()->rtmdp()} {
        iterate(m_rootp);
        iterate(netlistp);
    }
    ~RtmdDumpVarsVisitor() override = default;

public:
    static void apply(AstNetlist* netlistp) { RtmdDumpVarsVisitor{netlistp}; }
};

void V3Rtmd::scopedAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    RtmdScoped::apply(nodep);
    RtmdDumpVarsVisitor::apply(nodep);
    V3Global::dumpCheckGlobalTree("rtmdscoped", 0, dumpTreeEitherLevel() >= 3);
}
