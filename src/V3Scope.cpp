// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Break always into sensitivity block domains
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
// V3Scope's Transformations:
//
//      For every CELL that references this module, create a
//              SCOPE
//                      {all blocked statements}
//
//      Wrap each statement accessing members of interfaces through virtual
//      interfaces into an AstHidden, listing the variables of these members
//      in all instances, so the analyses see what the statement may access.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Scope.h"

#include "V3ConstPool.h"
#include "V3Control.h"

#include <set>
#include <unordered_map>

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Scope class functions

class ScopeVisitor final : public VNVisitor {
    // NODE STATE
    // AstVar::user1p           -> AstVarScope*.  Replacement for this variable
    // AstCell::user2p          -> AstScope*.  The scope created inside the cell
    // AstTask::user2p          -> AstTask*.  Replacement task
    // AstRtmdHier::user2()     -> bool.  Iterated already, under the scope of its instance
    // AstNodeModule::user3()   -> uint64_t.  Pending instantiations of this module
    const VNUser1InUse m_inuser1;
    const VNUser2InUse m_inuser2;
    const VNUser3InUse m_inuser3;

    // TYPES
    // These cannot be unordered unless make a specialized hashing pair (gcc-8)
    using VarScopeMap = std::map<std::pair<AstVar*, AstScope*>, AstVarScope*>;
    // A member accessed through a virtual interface, and whether it is written
    using VifAccess = std::pair<AstVar*, bool>;

    // STATE, inside processing a single module
    AstNodeModule* m_modp = nullptr;  // Current module
    AstNodeProcedure* m_procedurep = nullptr;  // Current procedure
    AstScope* m_scopep = nullptr;  // Current scope we are building
    // STATE, for passing down one level of hierarchy (may need save/restore)
    AstCell* m_aboveCellp = nullptr;  // Cell that instantiates this module
    AstScope* m_aboveScopep = nullptr;  // Scope that instantiates this scope
    bool m_last = false;  // Scoping the last instantiation of the current module

    std::unordered_map<AstNodeModule*, AstScope*>
        m_classOrPackageScopes;  // Scopes for each class or package
    VarScopeMap m_varScopes;  // Varscopes created for each scope and var
    // Varrefs-in-scopes needing fixup when done
    std::vector<std::pair<AstVarRef*, AstScope*>> m_varRefScopes;
    std::vector<AstScope*> m_scopes;  // Scopes awaiting attachment to their modules
    std::vector<AstRtmdHier*> m_classRtmdps;  // Descriptors of classes, to place at the root
    std::vector<VifAccess> m_vifAccesses;  // Made by the current statement
    // Statements accessing members through virtual interfaces, and these accesses
    std::vector<std::pair<AstNodeStmt*, std::vector<VifAccess>>> m_vifStmts;
    bool m_inNba = false;  // Under LHS of an NBA, whose target is written by its commit, not by it
    bool m_inMemberFrom = false;  // Under MemberRef::fromp(), which is only read, even on an LHS

    // METHODS

    // Count module instantiations, visiting cells the same way the traversal below does
    static void countInstantiations(AstNodeModule* modp) {
        modp->user3Inc();
        for (AstNode* const stmtp : modp->stmtspList()) {
            if (const AstCell* const cellp = VN_CAST(stmtp, Cell)) {
                countInstantiations(cellp->modp());
            }
        }
    }

    // Copy, or move (on the last instantiation), the given node under
    // the current scope, and return the version now under the scope
    template <typename T_Node>
    T_Node* cloneOrMove(T_Node* nodep) {
        T_Node* clonep;
        if (m_last) {
            nodep->unlinkFrBack();
            clonep = nodep;
        } else {
            clonep = nodep->cloneTree(false);
        }
        nodep->user2p(clonep);
        m_scopep->addBlocksp(clonep);
        return clonep;
    }

    void cleanupVarRefs() {
        for (const auto& itr : m_varRefScopes) {
            AstVarRef* const nodep = itr.first;
            AstScope* scopep = itr.second;
            if (nodep->classOrPackagep()
                && !VN_IS(nodep->classOrPackagep(),
                          Module)) {  // Module scopes are not in m_classOrPackageScopes
                const auto it2 = m_classOrPackageScopes.find(nodep->classOrPackagep());
                UASSERT_OBJ(it2 != m_classOrPackageScopes.end(), nodep,
                            "Can't locate class or package scope");
                scopep = it2->second;
            }
            nodep->classOrPackagep(nullptr);  // No longer needed after V3Scope
            // Search up the scope hierarchy for the variable
            AstVarScope* varscp = nullptr;
            AstScope* searchScopep = scopep;
            while (searchScopep) {
                const auto it3 = m_varScopes.find(std::make_pair(nodep->varp(), searchScopep));
                if (it3 != m_varScopes.end()) {
                    varscp = it3->second;
                    break;
                }
                searchScopep = searchScopep->aboveScopep();
            }
            UASSERT_OBJ(varscp, nodep, "Can't locate varref scope");
            nodep->varScopep(varscp);
        }
    }

    // Wrap the statements accessing members through virtual interfaces, now that the variables
    // of all instances exist. Each member gets one shared proxy variable on the top scope so
    // the AST grows as O(statements + instances) rather than O(statements * instances).
    void wrapVifAccesses(AstNetlist* netlistp) {
        if (m_vifStmts.empty()) return;
        const V3Scope::VarScopesOfVar vscps = V3Scope::virtIfaceVscps(netlistp);
        AstTopScope* const topScopep = netlistp->topScopep();
        std::unordered_map<AstVar*, AstVarScope*> proxies;  // Interface member -> proxy VarScope
        size_t proxyIdx = 0;
        for (const auto& stmtAccesses : m_vifStmts) {
            AstNodeStmt* const stmtp = stmtAccesses.first;
            FileLine* const flp = stmtp->fileline();
            AstHidden* hiddenp = nullptr;
            std::set<VifAccess> shown;  // Each member once as read, and once as written
            for (const VifAccess& access : stmtAccesses.second) {
                // Members that cannot change, e.g. sub-interfaces, have no variables listed
                AstVar* const memberp = access.first;
                if (vscps.count(memberp) && shown.insert(access).second) {
                    AstVarScope*& proxypr = proxies[memberp];
                    if (!proxypr) {
                        proxypr = topScopep->createTemp(
                            "__VvifProxy__" + std::to_string(proxyIdx++) + "__" + memberp->name(),
                            netlistp->findBitDType());
                        proxypr->varp()->noReset(true);
                        proxypr->varp()->vifProxyForp(memberp);
                    }
                    if (!hiddenp) {
                        hiddenp = new AstHidden{flp, nullptr};
                        stmtp->replaceWith(hiddenp);
                        hiddenp->addStmtsp(stmtp);
                    }
                    if (access.second) {
                        hiddenp->addWrsp(new AstVarRef{flp, proxypr, VAccess::WRITE});
                    } else {
                        hiddenp->addRdsp(new AstVarRef{flp, proxypr, VAccess::READ});
                    }
                }
            }
        }
    }

    // VISITORS
    void visit(AstNetlist* nodep) override {
        AstNodeModule* const modp = nodep->topModulep();
        if (!modp) {
            nodep->v3error("No top level module found");
            return;
        }
        // Operate starting at the top of the hierarchy
        m_aboveCellp = nullptr;
        m_aboveScopep = nullptr;
        countInstantiations(modp);
        iterate(modp);
        // Defer attachment until all instances are visited so cell collection and child
        // iteration do not rescan a growing list of completed scopes.
        for (AstScope* const scopep : m_scopes) scopep->modp()->addStmtsp(scopep);
        // Classes are not per instance, so their descriptors are under the root
        for (AstRtmdHier* const levelp : m_classRtmdps) {
            nodep->topScopep()->rtmdp()->addItemsp(levelp);
        }
        if (v3Global.opt.mtasks()) V3Control::applyThreadsGroupWorkers(m_scopes);
        cleanupVarRefs();
        wrapVifAccesses(nodep);
    }
    void visit(AstNodeModule* nodep) override {
        // Create required blocks and add to module
        string scopename;
        if (!m_aboveScopep) {
            scopename = "TOP";
        } else {
            scopename = m_aboveScopep->name() + "." + m_aboveCellp->name();
            // The top modules are directly under 'TOP'
            if (m_aboveScopep->isTop() && VN_IS(nodep, Module)) {
                v3Global.rootp()->addL2Name(AstNode::prettyName(m_aboveCellp->name()));
            }
        }

        UINFO(4, " MOD AT " << scopename << "  " << nodep);
        AstNode::user1ClearTree();

        m_scopep = new AstScope{
            (m_aboveCellp ? static_cast<AstNode*>(m_aboveCellp) : static_cast<AstNode*>(nodep))
                ->fileline(),
            nodep, scopename, m_aboveScopep, m_aboveCellp};
        if (VN_IS(nodep, Package)) m_classOrPackageScopes.emplace(nodep, m_scopep);

        // Get list of cells before we edit, to avoid excess visits (issue #6059)
        std::deque<AstCell*> cells;
        for (AstNode* const cellnextp : nodep->stmtspList()) {
            if (AstCell* const cellp = VN_CAST(cellnextp, Cell)) cells.push_back(cellp);
        }

        // Now for each child cell, iterate the module this cell points to
        for (AstCell* const cellp : cells) {
            VL_RESTORER(m_scopep);  // Protects m_scopep set in called module
            // which is "above" in this code, but later in code execution order
            VL_RESTORER(m_aboveCellp);
            VL_RESTORER(m_aboveScopep);
            {
                m_aboveCellp = cellp;
                m_aboveScopep = m_scopep;
                AstNodeModule* const modp = cellp->modp();
                UASSERT_OBJ(modp, cellp, "Unlinked mod");
                iterate(modp);  // Recursive call to visit(AstNodeModule)
                // Remember newly created scope
                cellp->user2p(m_scopep);
            }
        }

        // Create scope for the current usage of this module
        UINFO(4, " back AT " << scopename << "  " << nodep);
        AstNode::user1ClearTree();
        m_modp = nodep;
        if (m_modp->isTop()) {
            v3Global.rootp()->createTopScope(m_scopep);
        } else {
            m_scopes.push_back(m_scopep);
        }

        // Copy blocks into this scope
        {
            VL_RESTORER(m_last);
            const uint64_t nInsts = nodep->user3();
            UASSERT_OBJ(nInsts, nodep, "Module scoped more times than instantiated");
            nodep->user3(nInsts - 1);
            m_last = nInsts == 1;
            iterateChildren(nodep);
        }

        // ***Note m_scopep is passed back to the caller of the routine (above)
    }
    void visit(AstClass* nodep) override {
        // Create required blocks and add to module
        VL_RESTORER(m_scopep);
        VL_RESTORER(m_aboveCellp);
        VL_RESTORER(m_aboveScopep);
        VL_RESTORER(m_modp);
        m_aboveScopep = m_scopep;
        m_modp = nodep;

        string scopename;
        if (!m_aboveScopep) {
            scopename = "TOP";
        } else {
            scopename = m_aboveScopep->name() + "." + nodep->name();
        }

        UINFO(4, " CLASS AT " << scopename << "  " << nodep);
        AstNode::user1ClearTree();

        const AstNode* const abovep
            = (m_aboveCellp ? static_cast<AstNode*>(m_aboveCellp) : static_cast<AstNode*>(nodep));
        m_scopep
            = new AstScope{abovep->fileline(), m_modp, scopename, m_aboveScopep, m_aboveCellp};
        m_classOrPackageScopes.emplace(nodep, m_scopep);

        // Create scope for the current usage of this cell
        AstNode::user1ClearTree();
        m_scopes.push_back(m_scopep);

        iterateChildren(nodep);
    }
    void visit(AstCellInline* nodep) override {  //
        if (!v3Global.opt.vpi()) return;
        m_scopep->addInlinesp(
            new AstCellInlineScope{nodep->fileline(), nodep->name(), nodep->origModName()});
    }
    void visit(AstActive* nodep) override {  // LCOV_EXCL_LINE
        nodep->v3fatalSrc("Actives now made after scoping");
    }
    void visit(AstNodeProcedure* nodep) override {
        // Add to list of blocks under this scope
        // Check don't miss varref scope assignments
        UASSERT_OBJ(!m_procedurep, nodep, "prodedure in procedure");
        VL_RESTORER(m_procedurep);
        m_procedurep = nodep;
        UINFO(4, "    Move " << nodep);
        // We iterate under the *clone*
        iterateChildren(cloneOrMove(nodep));
    }
    void visit(AstAlias* nodep) override {
        // Add to list of blocks under this scope
        UINFO(4, "    Move " << nodep);
        // We iterate under the *clone*
        iterateChildren(cloneOrMove(nodep));
    }
    void visit(AstAliasScope* nodep) override {
        // Copy under the scope but don't recurse
        UINFO(4, "    Move " << nodep);
        // We iterate under the *clone*
        iterateChildren(cloneOrMove(nodep));
    }
    void visit(AstRtmdHier* nodep) override {
        // The level of an instance, spliced in after its instance entry,
        // was iterated already when the instance was scoped
        if (nodep->user2()) return;

        // A hierarchy level within the descriptor of a module (e.g. block/function/etc.)
        if (nodep != m_modp->rtmdp()) {
            iterateChildren(nodep);
            return;
        }

        // A class has a single scope, so its descriptor is moved, then placed at the root
        if (VN_IS(m_modp, Class)) {
            nodep->unlinkFrBack();
            iterateChildren(nodep);
            m_classRtmdps.push_back(nodep);
            return;
        }

        // The descriptor of the module itself
        AstRtmdHier* const clonep = m_last ? nodep->unlinkFrBack() : nodep->cloneTree(false);
        // Iterate under the *clone*, which inlines the descriptors of sub-instances
        iterateChildren(clonep);

        // The descriptor of the top scope is the root, all others were inlined into it
        if (m_modp->isTop()) {
            v3Global.rootp()->topScopep()->rtmdp(clonep);
            return;
        }

        // The instance entry in the parent inlines it
        clonep->user2(true);
        m_scopep->rtmdp(clonep);
    }
    void visit(AstRtmdInstance* nodep) override {
        // Inline the Rtmd of the instance after this descriptor
        AstRtmdHier* const levelp = VN_AS(nodep->cellp()->user2p(), Scope)->rtmdp();
        nodep->addNextHere(levelp);
        // It's independent of the cell from here on
        nodep->cellp(nullptr);
    }
    void visit(AstCFunc* nodep) override {
        // Add to list of blocks under this scope
        UINFO(4, "    CFUNC " << nodep);
        AstCFunc* const clonep = cloneOrMove(nodep);
        clonep->scopep(m_scopep);
        // We iterate under the *clone*
        iterateChildren(clonep);
    }
    void visit(AstNodeFTask* nodep) override {
        // Add to list of blocks under this scope
        UINFO(4, "    FTASK " << nodep);
        AstNodeFTask* const clonep = [&]() {
            VL_RESTORER(m_last);
            // Only one scope will be created, so avoid pointless cloning
            if (nodep->classMethod()) m_last = true;
            return cloneOrMove(nodep);
        }();
        clonep->user2p(clonep);  // For recursive self-references after cloneTree
        // We iterate under the *clone*
        iterateChildren(clonep);
    }
    void visit(AstVar* nodep) override {
        // Make new scope variable
        if (!nodep->user1p()) {
            AstScope* scopep = m_scopep;
            if (const AstIfaceRefDType* const ifrefp = VN_CAST(nodep->dtypep(), IfaceRefDType)) {
                // Attach every non-virtual interface variable its inner scope
                if (ifrefp->cellp()) scopep = VN_AS(ifrefp->cellp()->user2p(), Scope);
            }
            AstVarScope* const varscp = new AstVarScope{nodep->fileline(), scopep, nodep};
            UINFO(6, "   New scope " << varscp);
            if (m_aboveCellp && !m_aboveCellp->isTrace()) varscp->trace(false);
            nodep->user1p(varscp);
            UASSERT_OBJ(m_scopep, nodep, "No scope for var");
            m_varScopes.emplace(std::make_pair(nodep, m_scopep), varscp);
            m_scopep->addVarsp(varscp);
        }
        // Net delay is an AstDelay under AstVar, not a standalone statement
        if (AstDelay* const delayp = nodep->delayp()) {
            VL_RESTORER_CLEAR(m_vifAccesses);
            iterateChildren(delayp);
        }
        iterateAndNextNull(nodep->childDTypep());
        iterateAndNextNull(nodep->valuep());
        iterateAndNextNull(nodep->attrsp());
    }
    void visit(AstVarRef* nodep) override {
        // VarRef needs to point to VarScope
        // Make sure variable has made user1p.
        UASSERT_OBJ(nodep->varp(), nodep, "Unlinked");
        // We may have not made the variable yet, and we can't make it now as
        // the var's referenced package etc might not be created yet.
        // So push to a list and post-correct.
        // No check here for nodep->classOrPackagep(), will check when walk list.
        m_varRefScopes.emplace_back(nodep, m_scopep);
    }
    void visit(AstScopeName* nodep) override {
        // If there's a %m in the display text, we add a special node that will contain the name()
        const string prefix = "__DOT__"s + m_scopep->name();
        // TOP and above will be the user's name().
        // Note 'TOP.' is stripped by scopePrettyName
        // To keep correct visual order, must add before existing
        nodep->scopeAttr(prefix + nodep->scopeAttr());
        nodep->scopeEntr(prefix + nodep->scopeEntr());
        iterateChildren(nodep);
    }
    void visit(AstScope* nodep) override {
        UASSERT_OBJ(nodep->isTop(), nodep,
                    "Non-top scopes must remain detached until all instances are scoped");
    }
    void visit(AstNodeAssign* nodep) override {
        VL_RESTORER_CLEAR(m_vifAccesses);
        VL_RESTORER(m_inNba);
        VL_RESTORER(m_inMemberFrom);
        m_inNba = false;
        m_inMemberFrom = false;
        iterateAndNextNull(nodep->rhsp());
        // timingControlp() is attached to the assignment (e.g. AstDelay), not a standalone
        // statement, so keep any accesses in it on this assignment instead of wrapping it
        if (AstNode* const controlp = nodep->timingControlp()) {
            if (VN_IS(controlp, NodeStmt)) {
                iterateChildren(controlp);
            } else {
                iterate(controlp);
            }
        }
        m_inNba = VN_IS(nodep, AssignDly);
        iterateAndNextNull(nodep->lhsp());
        if (!m_vifAccesses.empty()) m_vifStmts.emplace_back(nodep, std::move(m_vifAccesses));
    }
    void visit(AstNodeStmt* nodep) override {
        VL_RESTORER_CLEAR(m_vifAccesses);
        VL_RESTORER(m_inNba);
        VL_RESTORER(m_inMemberFrom);
        m_inNba = false;
        m_inMemberFrom = false;
        iterateChildren(nodep);
        if (!m_vifAccesses.empty()) m_vifStmts.emplace_back(nodep, std::move(m_vifAccesses));
    }
    void visit(AstNodeFTaskRef* nodep) override {
        VL_RESTORER(m_inNba);
        VL_RESTORER(m_inMemberFrom);
        m_inNba = false;
        m_inMemberFrom = false;
        iterateChildren(nodep);
    }
    void visit(AstSenTree* nodep) override {
        // Sensitivities through virtual interfaces are handled by their triggers
        VL_RESTORER_CLEAR(m_vifAccesses);
        iterateChildren(nodep);
    }
    void visit(AstMemberRef* nodep) override {
        {
            VL_RESTORER(m_inMemberFrom);
            m_inMemberFrom = true;
            iterateChildren(nodep);
        }
        if (!VN_IS(nodep->fromp()->dtypep()->skipRefp(), IfaceRefDType)) return;
        // The handle of an outer MemberRef is only read, even when V3LinkLValue marked the LHS
        // chain as WRITE
        if (m_inMemberFrom || nodep->access().isReadOrRW()) {
            m_vifAccesses.emplace_back(nodep->varp(), false);
        }
        // V3Delayed shows the target of an NBA as written by its commit
        if (!m_inMemberFrom && nodep->access().isWriteOrRW() && !m_inNba) {
            m_vifAccesses.emplace_back(nodep->varp(), true);
        }
    }
    //--------------------
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit ScopeVisitor(AstNetlist* nodep) { iterate(nodep); }
    ~ScopeVisitor() override = default;
};

//######################################################################
// Scope cleanup -- remove unused activates

class ScopeCleanupVisitor final : public VNVisitor {
    // STATE
    AstScope* m_scopep = nullptr;  // Current scope we are building

    // METHODS

    // VISITORS
    void visit(AstScope* nodep) override {
        // Want to ignore blocks under it
        VL_RESTORER(m_scopep);
        m_scopep = nodep;
        iterateChildren(nodep);
    }

    virtual void movedDeleteOrIterate(AstNode* nodep) {
        if (m_scopep) {
            // The new block; repair varrefs
            iterateChildren(nodep);
        } else {
            // A block that was just moved under a scope, Kill it.
            // Certain nodes can be referenced later in this pass, notably
            // an FTaskRef needs to access the FTask to find the cloned task
            VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
        }
    }

    void visit(AstNodeProcedure* nodep) override { movedDeleteOrIterate(nodep); }
    void visit(AstAlias* nodep) override { movedDeleteOrIterate(nodep); }
    void visit(AstAliasScope* nodep) override { movedDeleteOrIterate(nodep); }
    void visit(AstRtmdHier*) override {}  // Nothing to clean up in descriptors
    void visit(AstNodeFTask* nodep) override { movedDeleteOrIterate(nodep); }
    void visit(AstCFunc* nodep) override { movedDeleteOrIterate(nodep); }

    void visit(AstVarXRef* nodep) override {
        // The crossrefs are dealt with in V3LinkDot
        nodep->varp(nullptr);
    }
    void visit(AstNodeFTaskRef* nodep) override {
        // The crossrefs are dealt with in V3LinkDot
        UINFO(9, "   Old pkg-taskref " << nodep);
        if (nodep->classOrPackagep()) {
            // Point to the clone
            UASSERT_OBJ(nodep->taskp(), nodep, "Unlinked");
            AstNodeFTask* const newp = VN_AS(nodep->taskp()->user2p(), NodeFTask);
            UASSERT_OBJ(newp, nodep, "No clone for package function");
            nodep->taskp(newp);
            UINFO(9, "   New pkg-taskref " << nodep);
        } else if (!VN_IS(nodep, MethodCall)) {
            nodep->taskp(nullptr);
            VIsCached::clearCacheTree();
            UINFO(9, "   New pkg-taskref " << nodep);
        }
        iterateChildren(nodep);
    }
    void visit(AstModportFTaskRef* nodep) override {
        // The modport persists only for JSON dump
        // The crossrefs are dealt with in V3LinkDot
        nodep->ftaskp(nullptr);
        iterateChildren(nodep);
    }

    //--------------------
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit ScopeCleanupVisitor(AstNetlist* nodep) { iterate(nodep); }
    ~ScopeCleanupVisitor() override = default;
};

//######################################################################
// Scope class functions

void V3Scope::scopeAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    {
        const ScopeVisitor visitor{nodep};
        ScopeCleanupVisitor{nodep};
    }  // Destruct before checking
    V3ConstPool::setScoped();
    V3Global::dumpCheckGlobalTree("scope", 0, dumpTreeEitherLevel() >= 3);
}

V3Scope::VarScopesOfVar V3Scope::virtIfaceVscps(AstNetlist* nodep) {
    VarScopesOfVar vscps;
    if (!v3Global.hasVirtIfaces()) return vscps;
    for (AstNodeModule* const modp : nodep->modulespList()) {
        const AstIface* const ifacep = VN_CAST(modp, Iface);
        if (!ifacep || !ifacep->hasVirtualRef()) continue;
        // Interfaces are not inlined, so the scopes of all instances are under it
        for (AstNode* const stmtp : modp->stmtspList()) {
            const AstScope* const scopep = VN_CAST(stmtp, Scope);
            if (!scopep) continue;
            for (AstVarScope* const vscp : scopep->varspList()) {
                // Parameters and references to instances cannot change
                const AstVar* const varp = vscp->varp();
                if (varp->isParam() || varp->isIfaceRef()) continue;
                vscps[varp].push_back(vscp);
            }
        }
    }
    return vscps;
}

V3Scope::ProxyOfVar V3Scope::virtIfaceProxies(AstNetlist* nodep) {
    ProxyOfVar proxies;
    if (!v3Global.hasVirtIfaces()) return proxies;
    for (AstVarScope* const vscp : nodep->topScopep()->scopep()->varspList()) {
        if (const AstVar* const memberp = vscp->varp()->vifProxyForp()) proxies[memberp] = vscp;
    }
    return proxies;
}
