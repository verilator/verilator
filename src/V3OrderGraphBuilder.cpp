// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Block code ordering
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
//  Initial graph dependency builder for ordering
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Graph.h"
#include "V3OrderGraph.h"
#include "V3OrderInternal.h"
#include "V3Sched.h"
#include "V3Scope.h"
#include "V3VNUserAllocator.h"

#include <unordered_set>

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Order information stored under each AstNode::user1p()...

class OrderUser final {
    // Stored in AstVarScope::user1p, a list of all the various vertices
    // that can exist for one given scoped variable
public:
    // TYPES
    enum class VarVertexType : uint8_t {  // Types of vertices we can create
        STD = 0,
        PRE = 1,
        PORD = 2,
        POST = 3,
        STD_WR = 4,  // Write-side hub for virtual-interface proxies
        POST_WR = 5  // Post-write hub for virtual-interface proxies
    };

private:
    // Vertex of each type (if non-nullptr)
    std::array<OrderVarVertex*, static_cast<size_t>(VarVertexType::POST_WR) + 1> m_vertexps;

public:
    // METHODS
    OrderVarVertex* tryGetVarVertex(VarVertexType type) const {
        return m_vertexps[static_cast<unsigned>(type)];
    }
    OrderVarVertex* getVarVertex(OrderGraph* graphp, AstVarScope* varscp, VarVertexType type) {
        const unsigned idx = static_cast<unsigned>(type);
        OrderVarVertex* vertexp = m_vertexps[idx];
        if (!vertexp) {
            switch (type) {
            case VarVertexType::STD:
            case VarVertexType::STD_WR: vertexp = new OrderVarStdVertex{graphp, varscp}; break;
            case VarVertexType::PRE: vertexp = new OrderVarPreVertex{graphp, varscp}; break;
            case VarVertexType::PORD: vertexp = new OrderVarPordVertex{graphp, varscp}; break;
            case VarVertexType::POST:
            case VarVertexType::POST_WR: vertexp = new OrderVarPostVertex{graphp, varscp}; break;
            }
            m_vertexps[idx] = vertexp;
        }
        return vertexp;
    }

    // CONSTRUCTORS
    OrderUser() { m_vertexps.fill(nullptr); }
    ~OrderUser() = default;
};

//######################################################################
// OrderBuildVisitor builds the ordering graph of the entire netlist, and
// removes any nodes that are no longer required once the graph is built

class OrderGraphBuilder final : public VNVisitorConst {
    // TYPES
    enum VarUsage : uint8_t { VU_CON = 0x1, VU_GEN = 0x2 };
    enum VarAccess : uint8_t { VA_READ = 0x1, VA_WRITE = 0x2 };
    using VarVertexType = OrderUser::VarVertexType;

    // NODE STATE
    //  AstVarScope::user1    -> OrderUser instance for variable (via m_orderUser)
    //  AstVarScope::user2    -> VarUsage within logic blocks
    //  AstVarScope::user3    -> bool: explicit hybrid sensitivity of current process
    //  AstVarScope::user4    -> VarAccess within logic blocks
    const VNUser1InUse user1InUse;
    const VNUser2InUse user2InUse;
    const VNUser3InUse user3InUse;
    const VNUser4InUse user4InUse;
    VNUser1Allocator<AstVarScope, OrderUser> m_orderUser;

    // STATE
    OrderGraph* const m_graphp;  // The ordering graph built by this visitor
    OrderLogicVertex* m_logicVxp = nullptr;  // Current logic block being analyzed
    std::vector<AstVarScope*> m_accessedVscps;  // Variables accessed by the current logic block
    // Virtual-interface proxy variables seen, for linking hub edges to concrete instances
    std::vector<AstVarScope*> m_vifProxies;
    std::unordered_set<AstVarScope*> m_vifProxySet;
    V3Scope::VarScopesOfVar m_ifaceVscps;  // Lazily populated interface member -> instances
    bool m_haveIfaceVscps = false;  // Whether m_ifaceVscps has been populated

    // The process being analyzed
    const V3Sched::Process* m_processp = nullptr;
    // Sensitivity list for clocked logic, nullptr for combinational and hybrid logic
    const OrderDomain* m_domainp = nullptr;
    // Sensitivity list for hybrid logic, nullptr for everything else
    const OrderDomain* m_hybridp = nullptr;

    bool m_inClocked = false;  // Processing clocked logic
    bool m_inPre = false;  // Underneath AlwaysPre
    bool m_inPost = false;  // Underneath AstAlwaysPost
    const bool m_parallel;  // Ordering for multi-threaded execution (record variable accesses)

    // What covergroup reference formal arguments are bound to at construction
    const V3Sched::CovergroupRefBindings& m_cgRefBindings;
    // Bindings reachable from the covergroup sample() being walked, nullptr when not in one
    const V3Sched::CovergroupRefBindings::Bindings* m_cgRefBoundps = nullptr;

    // METHODS

    void iterateLogic(AstNodeProcedure* nodep) {
        UASSERT_OBJ(!m_logicVxp, nodep, "Should not nest");
        // Reset VarUsage and VarAccess
        AstNode::user2ClearTree();
        AstNode::user4ClearTree();
        // Create LogicVertex for this logic node
        m_logicVxp
            = new OrderLogicVertex{m_graphp, m_processp->m_scopep, m_domainp, m_hybridp, nodep};
        // Gather variable dependencies based on usage
        iterateChildrenConst(nodep);
        if (m_parallel) {
            // Emit one access record for each variable this logic block accessed
            for (AstVarScope* const vscp : m_accessedVscps) {
                const int recorded = vscp->user4();
                const VAccess access = recorded == (VA_READ | VA_WRITE) ? VAccess::READWRITE
                                       : recorded == VA_WRITE           ? VAccess::WRITE
                                                                        : VAccess::READ;
                m_logicVxp->addVarAccess(vscp, access);
            }
            m_accessedVscps.clear();
        }
        // Finished with this logic
        m_logicVxp = nullptr;
    }

    OrderVarVertex* getVarVertex(AstVarScope* varscp, VarVertexType type) {
        return m_orderUser(varscp).getVarVertex(m_graphp, varscp, type);
    }

    // VISITORS
    void visit(AstNodeVarRef* nodep) override {
        // As we explicitly not visit (see ignored nodes below) any subtree that is not relevant
        // for ordering, we should be able to assert this:
        UASSERT_OBJ(m_logicVxp, nodep, "AstVarRef not under logic");
        AstVarScope* const varscp = nodep->varScopep();
        UASSERT_OBJ(varscp, nodep, "Var didn't get varscoped in V3Scope.cpp");
        // Reading a covergroup 'ref' formal reads whatever it was bound to at construction.
        // The formal itself is a pointer member fixed at construction, so it is not itself
        // interesting to ordering.
        const AstVar* const varp = nodep->varp();
        if (m_cgRefBoundps && varp->covergroupRefMember()) {
            // Covergroup params are considered const-ref
            UASSERT_OBJ(nodep->access().isReadOnly(), nodep, "covergroup ref argument is written");
            for (AstVarScope* const boundp : *m_cgRefBoundps) {
                accountVarAccess(boundp, VAccess::READ, nodep);
            }
        } else {
            accountVarAccess(varscp, nodep->access(), nodep);
        }
    }

    // Record the raw access for the multi-threaded data hazard fixer
    void recordRawAccess(AstVarScope* varscp, const VAccess& access, AstNode* nodep) {
        if (!m_parallel) return;
        uint8_t recorded = 0;
        if (access.isWriteOrRW()) recorded |= VA_WRITE;
        if (access.isReadOrRW()) recorded |= VA_READ;
        UASSERT_OBJ(recorded, nodep, "Unknown variable access type");
        // Accumulate access type, record the variable on first access only
        if (!varscp->user4Or(recorded)) m_accessedVscps.push_back(varscp);
    }

    // Add the graph edges, and record the raw access, for one access of one variable
    void accountVarAccess(AstVarScope* varscp, const VAccess& access, AstNode* nodep) {
        // Variable reference in logic. Add data dependency.
        recordRawAccess(varscp, access, nodep);

        // Check whether this variable was already generated/consumed in the same logic. We
        // don't want to add extra edges if the logic has many usages of the same variable,
        // so only proceed on first encounter.
        const bool prevGen = varscp->user2() & VU_GEN;
        const bool prevCon = varscp->user2() & VU_CON;

        // Compute whether the variable is produced (written) here
        const bool gen = !prevGen && access.isWriteOrRW() && !varscp->varp()->ignoreSchedWrite();

        // Compute whether the value is consumed (read) here
        bool con = false;
        if (!prevCon && access.isReadOrRW()) {
            con = true;
            if (!m_inClocked) {
                // Only its implicit sensitivities trigger combinational logic
                if (!m_processp->m_implicitSen.count(varscp)) con = false;
                // References from within covergroups do not add to the combinational
                // sensitivity of the block
                if (m_cgRefBoundps) con = false;
            }
        }

        // Note: See V3OrderGraph.h about the roles of the various vertex types
        const AstVar* const vifMemberp = varscp->varp()->vifProxyForp();
        if (vifMemberp && (gen || con) && m_vifProxySet.insert(varscp).second) {
            m_vifProxies.push_back(varscp);
        }

        // Variable is produced
        if (gen) {
            // Update VarUsage
            varscp->user2Or(VU_GEN);
            const VarVertexType stdType = vifMemberp ? VarVertexType::STD_WR : VarVertexType::STD;
            const VarVertexType postType
                = vifMemberp ? VarVertexType::POST_WR : VarVertexType::POST;
            // Add edges for produced variables
            if (m_inPost) {
                if (!varscp->varp()->ignorePostWrite()) {
                    // Add edge from producing LogicVertex -> produced VarStdVertex
                    OrderVarVertex* const varVxp = getVarVertex(varscp, stdType);
                    m_graphp->addHardEdge(m_logicVxp, varVxp, WEIGHT_NORMAL);
                }
                OrderVarVertex* const postVxp = getVarVertex(varscp, postType);
                // Add edge from produced VarPostVertex -> to producing LogicVertex
                m_graphp->addHardEdge(postVxp, m_logicVxp, WEIGHT_POST);
            } else if (!m_inClocked) {  // Combinational logic
                // Add edge from producing LogicVertex -> produced VarStdVertex
                OrderVarVertex* const varVxp = getVarVertex(varscp, stdType);
                m_graphp->addHardEdge(m_logicVxp, varVxp, WEIGHT_NORMAL);
                // Add edge from produced VarPostVertex -> to producing LogicVertex
                OrderVarVertex* const postVxp = getVarVertex(varscp, postType);
                m_graphp->addHardEdge(postVxp, m_logicVxp, WEIGHT_POST);
            } else if (m_inPre) {  // AstAlwaysPre
                // Add edge from producing LogicVertex -> produced VarPordVertex
                OrderVarVertex* const ordVxp = getVarVertex(varscp, VarVertexType::PORD);
                m_graphp->addHardEdge(m_logicVxp, ordVxp, WEIGHT_NORMAL);
                // Add edge from producing LogicVertex -> produced VarStdVertex
                OrderVarVertex* const varVxp = getVarVertex(varscp, stdType);
                m_graphp->addHardEdge(m_logicVxp, varVxp, WEIGHT_NORMAL);
            } else {
                // Sequential (clocked) logic
                // Add edge from produced VarPordVertex -> to producing LogicVertex
                OrderVarVertex* const ordVxp = getVarVertex(varscp, VarVertexType::PORD);
                m_graphp->addHardEdge(ordVxp, m_logicVxp, WEIGHT_NORMAL);
                // Add edge from producing LogicVertex-> to produced VarStdVertex
                OrderVarVertex* const varVxp = getVarVertex(varscp, stdType);
                m_graphp->addHardEdge(m_logicVxp, varVxp, WEIGHT_NORMAL);
            }
        }

        // Variable is consumed
        if (con) {
            // Update VarUsage
            varscp->user2Or(VU_CON);
            // Add edges
            if (m_inPost) {
                // Combinational logic
                if (!varscp->varp()->ignorePostRead()) {
                    OrderVarVertex* const varVxp = getVarVertex(varscp, VarVertexType::STD);
                    // Add edge from consumed VarStdVertex -> to consuming LogicVertex
                    m_graphp->addHardEdge(varVxp, m_logicVxp, WEIGHT_MEDIUM);
                }
            } else if (!m_inClocked) {  // Combinational logic
                // If this hybrid process was cut on some concrete instances of a virtual-interface
                // member, connect only the non-cut instances directly so the cut stays broken
                bool hasCut = false;
                if (vifMemberp && m_hybridp) {
                    if (!m_haveIfaceVscps) {
                        m_ifaceVscps = V3Scope::virtIfaceVscps(v3Global.rootp());
                        m_haveIfaceVscps = true;
                    }
                    const auto it = m_ifaceVscps.find(vifMemberp);
                    if (it != m_ifaceVscps.end()) {
                        for (const AstVarScope* const ivscp : it->second) {
                            if (ivscp->user3()) {
                                hasCut = true;
                                break;
                            }
                        }
                    }
                }
                if (hasCut) {
                    for (AstVarScope* const ivscp : m_ifaceVscps.at(vifMemberp)) {
                        if (!ivscp->user3()) {
                            OrderVarVertex* const varVxp = getVarVertex(ivscp, VarVertexType::STD);
                            m_graphp->addHardEdge(varVxp, m_logicVxp, WEIGHT_MEDIUM);
                        }
                    }
                } else {
                    OrderVarVertex* const varVxp = getVarVertex(varscp, VarVertexType::STD);
                    // Add edge from consumed VarStdVertex -> to consuming LogicVertex
                    m_graphp->addHardEdge(varVxp, m_logicVxp, WEIGHT_MEDIUM);
                }
            } else if (m_inPre) {
                // AstAlwaysPre logic
                // Add edge from consumed VarPreVertex -> to consuming LogicVertex
                // This one is cutable (vs the producer) as there's only one such consumer,
                // but may be many producers
                OrderVarVertex* const preVxp = getVarVertex(varscp, VarVertexType::PRE);
                m_graphp->addSoftEdge(preVxp, m_logicVxp, WEIGHT_PRE);
            } else {
                // Sequential (clocked) logic
                // Add edge from consuming LogicVertex -> to consumed VarPreVertex
                // Generation of 'pre' because we want to indicate it should be before
                // AstAlwaysPre
                OrderVarVertex* const preVxp = getVarVertex(varscp, VarVertexType::PRE);
                m_graphp->addHardEdge(m_logicVxp, preVxp, WEIGHT_NORMAL);
                // Add edge from consuming LogicVertex -> to consumed VarPostVertex
                OrderVarVertex* const postVxp = getVarVertex(varscp, VarVertexType::POST);
                m_graphp->addHardEdge(m_logicVxp, postVxp, WEIGHT_POST);
            }
        }
    }
    // A call enqueuing an NBA in the function called accesses the global queue of NBAs (see
    // V3Delayed), ordering it before its commit, and serializing it with the others
    void accountEnqueuingCall(AstNodeCCall* nodep) {
        if (!nodep->mayEnqueueGlobalNBA()) return;
        accountVarAccess(v3Global.rootp()->nbaQueuep(), VAccess::READWRITE, nodep);
    }

    void visit(AstNodeCCall* nodep) override {
        iterateChildrenConst(nodep);
        accountEnqueuingCall(nodep);
    }
    // A covergroup sample() is not inlined and may read design signals through cross-scope
    // references held by the covergroup. This attributes those references to the calling block.
    void visit(AstCMethodCall* nodep) override {
        iterateChildrenConst(nodep);
        accountEnqueuingCall(nodep);
        AstCFunc* const funcp = nodep->funcp();
        if (!funcp->isCovergroupSample()) return;
        // Since sample is a built-in, we never expect recursion.
        UASSERT_OBJ(!m_cgRefBoundps, nodep, "Covergroup sample() calls another sample()");
        VL_RESTORER(m_cgRefBoundps);
        // Reference formals are bound per covergroup object. If the call handle matches
        // one that we recorded, use that info. If the call handle isn't something we
        // recorded (eg array-element construction), use the union of references across
        // the covergroup type.
        const AstVarScope* instp = nullptr;
        if (const AstVarRef* const fromRefp = VN_CAST(nodep->fromp(), VarRef)) {
            instp = fromRefp->varScopep();
        }
        m_cgRefBoundps = &m_cgRefBindings.forSample(instp, VN_AS(funcp->scopep()->modp(), Class));
        iterateChildrenConst(funcp);
    }

    //--- Logic akin to SystemVerilog Processes (AstNodeProcedure)
    void visit(AstInitial* nodep) override {  // LCOV_EXCL_START
        nodep->v3fatalSrc("AstInitial should not need ordering");
    }  // LCOV_EXCL_STOP
    void visit(AstInitialStatic* nodep) override {  // LCOV_EXCL_START
        nodep->v3fatalSrc("AstInitialStatic should not need ordering");
    }  // LCOV_EXCL_STOP
    void visit(AstInitialAutomatic* nodep) override {  //
        iterateLogic(nodep);
    }
    void visit(AstAlways* nodep) override {  //
        iterateLogic(nodep);
    }
    void visit(AstAlwaysPre* nodep) override {
        UASSERT_OBJ(!m_inPre, nodep, "Should not nest");
        VL_RESTORER(m_inPre);
        m_inPre = true;
        iterateLogic(nodep);
    }
    void visit(AstAlwaysPost* nodep) override {
        UASSERT_OBJ(!m_inPost, nodep, "Should not nest");
        VL_RESTORER(m_inPost);
        m_inPost = true;
        iterateLogic(nodep);
    }
    void visit(AstAlwaysObserved* nodep) override {  //
        iterateLogic(nodep);
    }
    void visit(AstAlwaysReactive* nodep) override {  //
        iterateLogic(nodep);
    }
    void visit(AstFinal* nodep) override {  // LCOV_EXCL_START
        nodep->v3fatalSrc("AstFinal should not need ordering");
    }  // LCOV_EXCL_STOP

    //--- Verilator concoctions
    void visit(AstNbaCommit* nodep) override {
        UASSERT_OBJ(m_inPost, nodep, "AstNbaCommit should be in AstAlwaysPost");
        // Commit the NBAs enqueued by clocked logic in the same pass, with the other NBAs. Like
        // any clocked reader, that logic is ordered before the post vertex of the queue. The
        // writes of the queue are ignored so V3SchedPartition does not pull every referencing
        // block into the 'act' region, so add the edge writing it would have here.
        OrderVarVertex* const postVxp
            = getVarVertex(nodep->queuep()->varScopep(), VarVertexType::POST);
        m_graphp->addHardEdge(postVxp, m_logicVxp, WEIGHT_POST);
        // Record edges for the variables that the commit might update
        iterateAndNextConstNull(nodep->targetsp());
    }

    //--- Ignored nodes
    void visit(AstVar*) override {}
    void visit(AstVarScope* nodep) override { nodep->v3fatalSrc("Should not reach V3Order"); }
    void visit(AstCell* nodep) override { nodep->v3fatalSrc("Should not reach V3Order"); }
    void visit(AstTypeTable* nodep) override { nodep->v3fatalSrc("Should not reach V3Order"); }
    void visit(AstClass* nodep) override { nodep->v3fatalSrc("Should not reach V3Order"); }
    void visit(AstCFunc*) override {
        // Calls to DPI exports handled with AstCCall. /* verilator public */ functions are
        // ignored for now (and hence potentially mis-ordered), but could use the same or
        // similar mechanism as DPI exports. Every other impure function (including those
        // that may set a non-local variable) must have been inlined in V3Task.
    }

    //---
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

    // CONSTRUCTOR
    OrderGraphBuilder(const std::vector<V3Sched::ProcessList*>& coll,
                      const V3Sched::TriggerKit& trigKit, AstVarScope* trigVscp,
                      const V3Sched::CovergroupRefBindings& cgRefBindings, bool parallel)
        : m_graphp{new OrderGraph{trigKit, trigVscp}}
        , m_parallel{parallel}
        , m_cgRefBindings{cgRefBindings} {
        // Build the graph
        for (const V3Sched::ProcessList* const procListp : coll) {
            for (const V3Sched::Process& process : *procListp) {
                VL_RESTORER(m_processp);
                VL_RESTORER(m_domainp);
                VL_RESTORER(m_hybridp);
                VL_RESTORER(m_inClocked);

                const AstSenTree* const senTreep = process.m_senTreep;

                m_processp = &process;
                m_inClocked = senTreep->hasClocked();

                // Combinational and hybrid logic will have it's domain assigned based on the
                // driver domains. For clocked logic, we already know its domain. Hybrid logic also
                // includes additional sensitivities.
                if (senTreep->hasHybrid()) {
                    m_hybridp = m_graphp->domainp(procListp->triggers(senTreep));
                    AstNode::user3ClearTree();
                    senTreep->foreach([](const AstVarRef* refp) {  //
                        refp->varScopep()->user3(true);
                    });
                } else if (!senTreep->hasCombo()) {
                    m_domainp = m_graphp->domainp(procListp->triggers(senTreep));
                }

                // Analyze the logic
                iterateConst(process.m_procp);
            }
        }

        // Connect virtual-interface proxy hub vertices to their concrete instance variables in
        // O(instances) per member, forming a 3-layer DAG (WR -> concrete -> RD) with no cycles
        if (!m_vifProxies.empty()) {
            if (!m_haveIfaceVscps) {
                m_ifaceVscps = V3Scope::virtIfaceVscps(v3Global.rootp());
                m_haveIfaceVscps = true;
            }
            for (AstVarScope* const proxyp : m_vifProxies) {
                const OrderUser& pUser = m_orderUser(proxyp);
                const auto it = m_ifaceVscps.find(proxyp->varp()->vifProxyForp());
                if (it == m_ifaceVscps.end()) continue;
                OrderVarVertex* const pStdWrp = pUser.tryGetVarVertex(VarVertexType::STD_WR);
                OrderVarVertex* const pStdRdp = pUser.tryGetVarVertex(VarVertexType::STD);
                OrderVarVertex* const pPrep = pUser.tryGetVarVertex(VarVertexType::PRE);
                OrderVarVertex* const pPostp = pUser.tryGetVarVertex(VarVertexType::POST);
                OrderVarVertex* const pPostWrp = pUser.tryGetVarVertex(VarVertexType::POST_WR);
                for (AstVarScope* const vscp : it->second) {
                    if (pStdWrp) {
                        m_graphp->addHardEdge(pStdWrp, getVarVertex(vscp, VarVertexType::STD),
                                              WEIGHT_NORMAL);
                    }
                    if (pStdRdp) {
                        m_graphp->addHardEdge(getVarVertex(vscp, VarVertexType::STD), pStdRdp,
                                              WEIGHT_NORMAL);
                    }
                    if (pPrep) {
                        m_graphp->addHardEdge(pPrep, getVarVertex(vscp, VarVertexType::PRE),
                                              WEIGHT_NORMAL);
                    }
                    if (pPostp) {
                        m_graphp->addHardEdge(pPostp, getVarVertex(vscp, VarVertexType::POST),
                                              WEIGHT_POST);
                    }
                    if (pPostWrp) {
                        m_graphp->addHardEdge(getVarVertex(vscp, VarVertexType::POST), pPostWrp,
                                              WEIGHT_POST);
                    }
                }
            }
        }
    }
    ~OrderGraphBuilder() override = default;

public:
    // Process the netlist and return the constructed ordering graph. It's 'process' because
    // this visitor does change the tree (removes some nodes related to DPI export trigger).
    static std::unique_ptr<OrderGraph> apply(const std::vector<V3Sched::ProcessList*>& coll,
                                             const V3Sched::TriggerKit& trigKit,
                                             AstVarScope* trigVscp,
                                             const V3Sched::CovergroupRefBindings& cgRefBindings,
                                             bool parallel) {
        return std::unique_ptr<OrderGraph>{
            OrderGraphBuilder{coll, trigKit, trigVscp, cgRefBindings, parallel}.m_graphp};
    }
};

std::unique_ptr<OrderGraph>
V3Order::buildOrderGraph(const V3Sched::TriggerKit& trigKit,  //
                         AstVarScope* trigVscp,  //
                         const std::vector<V3Sched::ProcessList*>& coll,  //
                         const V3Sched::CovergroupRefBindings& cgRefBindings,  //
                         bool parallel) {
    return OrderGraphBuilder::apply(coll, trigKit, trigVscp, cgRefBindings, parallel);
}
