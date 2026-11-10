// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Scheduling - replicate combinational logic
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
// Combinational (including hybrid) logic driven from both the 'act' and 'nba'
// region needs to be re-evaluated even if only one of those regions updates
// an input variable. We achieve this by replicating such combinational logic
// in both the 'act' and 'nba' regions.
//
// Furthermore we also replicate all combinational logic driven from a top
// level input into a separate 'ico' (Input Combinational) region which is
// executed at the beginning of the time step. This allows us to change both
// data and clock signals during the same 'eval' call while maintaining the
// combinational invariant required by V3Order.
//
// The implementation is a simple graph algorithm, where we build a dependency
// graph of all logic in the design, and then propagate the driving region
// information through it. We then replicate any logic into its additional
// driving regions.
//
// For more details, please see the internals documentation.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Graph.h"
#include "V3Sched.h"
#include "V3Scope.h"

VL_DEFINE_DEBUG_FUNCTIONS;

namespace V3Sched {

namespace {

// Driving region flags
enum RegionFlags : uint8_t {
    NONE = 0x0,  //
    INPUT = 0x1,  // Variable/logic is driven from top level input
    ACTIVE = 0x2,  // Variable/logic is driven from 'act' region logic
    NBA = 0x4,  // Variable/logic is driven from 'nba' region logic
    OBSERVED = 0x8,  // Variable/logic is driven from 'obs' region logic
    REACTIVE = 0x10,  // Variable/logic is driven from 're' region logic
};

//##############################################################################
// Data structures (graph types)

class SchedReplicateVertex VL_NOT_FINAL : public V3GraphVertex {
    VL_RTTI_IMPL(SchedReplicateVertex, V3GraphVertex)
    RegionFlags m_drivingRegions{RegionFlags::NONE};  // The regions driving this vertex

public:
    explicit SchedReplicateVertex(V3Graph* graphp)
        : V3GraphVertex{graphp} {}
    uint8_t drivingRegions() const { return m_drivingRegions; }
    void addDrivingRegions(uint8_t regions) {
        m_drivingRegions = static_cast<RegionFlags>(m_drivingRegions | regions);
    }

    // LCOV_EXCL_START // Debug code
    string dotColor() const override {
        switch (static_cast<unsigned>(m_drivingRegions)) {
        case NONE: return "black";
        case INPUT: return "red";
        case ACTIVE: return "green";
        case NBA: return "blue";
        case INPUT | ACTIVE: return "yellow";
        case INPUT | NBA: return "magenta";
        case ACTIVE | NBA: return "cyan";
        case INPUT | ACTIVE | NBA: return "gray80";  // don't want white on white background

        case REACTIVE: return "gray60";
        case REACTIVE | INPUT: return "lightcoral";
        case REACTIVE | ACTIVE: return "lightgreen";
        case REACTIVE | NBA: return "lightblue";
        case REACTIVE | INPUT | ACTIVE: return "lightyellow";
        case REACTIVE | INPUT | NBA: return "lightpink";
        case REACTIVE | ACTIVE | NBA: return "lightcyan";
        case REACTIVE | INPUT | ACTIVE | NBA: return "gray90";

        case OBSERVED: return "gray20";
        case OBSERVED | INPUT: return "darkred";
        case OBSERVED | ACTIVE: return "darkgreen";
        case OBSERVED | NBA: return "darkblue";
        case OBSERVED | INPUT | ACTIVE: return "gold";
        case OBSERVED | INPUT | NBA: return "purple";
        case OBSERVED | ACTIVE | NBA: return "darkcyan";
        case OBSERVED | INPUT | ACTIVE | NBA: return "gray30";

        case REACTIVE | OBSERVED: return "gray40";
        case REACTIVE | OBSERVED | INPUT: return "indianred";
        case REACTIVE | OBSERVED | ACTIVE: return "olive";
        case REACTIVE | OBSERVED | NBA: return "dodgerBlue";
        case REACTIVE | OBSERVED | INPUT | ACTIVE: return "khaki";
        case REACTIVE | OBSERVED | INPUT | NBA: return "plum";
        case REACTIVE | OBSERVED | ACTIVE | NBA: return "lightSeaGreen";
        case REACTIVE | OBSERVED | INPUT | ACTIVE | NBA: return "gray50";
        default: v3fatalSrc("There are only 5 region bits"); return "";
        }
    }
    // LCOV_EXCL_STOP
};

class SchedReplicateLogicVertex final : public SchedReplicateVertex {
    VL_RTTI_IMPL(SchedReplicateLogicVertex, SchedReplicateVertex)
    const Process& m_process;  // The process this vertex represents
    RegionFlags const m_assignedRegion;  // The region this logic is originally assigned to

public:
    SchedReplicateLogicVertex(V3Graph* graphp, const Process& process, RegionFlags assignedRegion)
        : SchedReplicateVertex{graphp}
        , m_process{process}
        , m_assignedRegion{assignedRegion} {
        addDrivingRegions(assignedRegion);
    }
    const Process& process() const { return m_process; }
    RegionFlags assignedRegion() const { return m_assignedRegion; }

    // For graph dumping
    string name() const override VL_MT_STABLE { return m_process.m_procp->fileline()->ascii(); };
    string dotShape() const override { return "rectangle"; }
};

class SchedReplicateVarVertex final : public SchedReplicateVertex {
    VL_RTTI_IMPL(SchedReplicateVarVertex, SchedReplicateVertex)
    AstVarScope* const m_vscp;  // The AstVarScope this vertex represents

public:
    SchedReplicateVarVertex(V3Graph* graphp, AstVarScope* vscp)
        : SchedReplicateVertex{graphp}
        , m_vscp{vscp} {
        // Top level inputs are
        if (varp()->isPrimaryInish() || varp()->isSigUserRWPublic() || varp()->sampled()
            || varp()->isWrittenByDpi() || varp()->sensIfacep() || varp()->isVirtIface()) {
            addDrivingRegions(INPUT);
        }
        // Currently we always execute suspendable processes at the beginning of
        // the act region, which means combinational logic driven from a suspendable
        // processes must be present in the 'act' region
        if (varp()->isWrittenBySuspendable()) addDrivingRegions(ACTIVE);
    }
    AstVarScope* vscp() const { return m_vscp; }
    AstVar* varp() const { return m_vscp->varp(); }
    AstScope* scopep() const { return m_vscp->scopep(); }

    // For graph dumping
    string name() const override VL_MT_STABLE { return m_vscp->name(); }
    string dotShape() const override { return varp()->isPrimaryInish() ? "invhouse" : "ellipse"; }
};

class Graph final : public V3Graph {};

//##############################################################################
// Algorithm implementation

std::unique_ptr<Graph> buildGraph(const LogicRegions& logicRegions) {
    std::unique_ptr<Graph> graphp{new Graph};

    // AstVarScope::user1() -> VarVertx
    const VNUser1InUse user1InUse;
    const auto getVarVertex = [&](AstVarScope* vscp) {
        if (!vscp->user1p()) vscp->user1p(new SchedReplicateVarVertex{graphp.get(), vscp});
        return vscp->user1u().to<SchedReplicateVarVertex*>();
    };

    const auto addEdge = [&](SchedReplicateVertex* fromp, SchedReplicateVertex* top) {
        new V3GraphEdge{graphp.get(), fromp, top, 1};
    };

    // Separate write-side and read-side hub vertices per virtual-interface member
    std::unordered_map<const AstVar*, SchedReplicateVarVertex*> proxyWr;
    std::unordered_map<const AstVar*, SchedReplicateVarVertex*> proxyRd;
    std::vector<const AstVar*> proxyOrder;
    V3Scope::VarScopesOfVar ifaceVscps;
    bool haveIfaceVscps = false;
    const auto ensureIfaceVscps = [&]() {
        if (!haveIfaceVscps) {
            ifaceVscps = V3Scope::virtIfaceVscps(v3Global.rootp());
            haveIfaceVscps = true;
        }
    };
    const auto getProxyVertex
        = [&](std::unordered_map<const AstVar*, SchedReplicateVarVertex*>& map,
              const std::unordered_map<const AstVar*, SchedReplicateVarVertex*>& otherMap,
              const AstVar* memberp, AstVarScope* proxyp) -> SchedReplicateVarVertex* {
        const auto pair = map.emplace(memberp, nullptr);
        if (pair.second) {
            if (!otherMap.count(memberp)) proxyOrder.push_back(memberp);
            pair.first->second = new SchedReplicateVarVertex{graphp.get(), proxyp};
        }
        return pair.first->second;
    };

    const VNUser4InUse user4InUse;  // AstVarScope::user4() -> bool: explicit hybrid sensitivity
    const auto addLogic = [&](RegionFlags region, const ProcessList& procList) {
        for (const Process& process : procList) {
            AstNodeProcedure* const nodep = process.m_procp;
            SchedReplicateLogicVertex* const lvtxp
                = new SchedReplicateLogicVertex{graphp.get(), process, region};
            const VNUser2InUse user2InUse;
            const VNUser3InUse user3InUse;

            const bool isHybrid = process.m_senTreep->hasHybrid();
            if (isHybrid) {
                AstNode::user4ClearTree();
                process.m_senTreep->foreach([](const AstVarRef* refp) {  //
                    refp->varScopep()->user4(true);
                });
            }

            nodep->foreach([&](AstVarRef* refp) {
                AstVarScope* const vscp = refp->varScopep();
                if (const AstVar* const memberp = vscp->varp()->vifProxyForp()) {
                    if (refp->access().isWriteOrRW() && !vscp->user2SetOnce()
                        && !VN_IS(nodep, AlwaysPostponed)) {
                        addEdge(lvtxp, getProxyVertex(proxyWr, proxyRd, memberp, vscp));
                    }
                    if (refp->access().isReadOrRW() && !vscp->user3SetOnce()
                        && process.m_implicitSen.count(vscp)) {
                        bool hasCut = false;
                        if (isHybrid) {
                            ensureIfaceVscps();
                            const auto it = ifaceVscps.find(memberp);
                            if (it != ifaceVscps.end()) {
                                for (const AstVarScope* const ivscp : it->second) {
                                    if (ivscp->user4()) {
                                        hasCut = true;
                                        break;
                                    }
                                }
                            }
                        }
                        if (hasCut) {
                            for (AstVarScope* const ivscp : ifaceVscps.at(memberp)) {
                                if (!ivscp->user4()) addEdge(getVarVertex(ivscp), lvtxp);
                            }
                        } else {
                            addEdge(getProxyVertex(proxyRd, proxyWr, memberp, vscp), lvtxp);
                        }
                    }
                    return;
                }
                SchedReplicateVarVertex* const vvtxp = getVarVertex(vscp);
                // If written, add logic -> var edge
                // Note: See V3Order for why AlwaysPostponed is safe to be ignored. We ignore
                // it as otherwise we would end up with a false cycle.
                if (refp->access().isWriteOrRW() && !refp->varp()->ignoreSchedWrite()
                    && !vscp->user2SetOnce() && !VN_IS(nodep, AlwaysPostponed)) {  //
                    addEdge(lvtxp, vvtxp);
                }
                // If an implicit sensitivity, add var -> logic edge. Clocked logic has none.
                if (refp->access().isReadOrRW() && !vscp->user3SetOnce()
                    && process.m_implicitSen.count(vscp)) {  //
                    addEdge(vvtxp, lvtxp);
                }
            });
        }
    };

    addLogic(ACTIVE, logicRegions.m_pre);
    addLogic(ACTIVE, logicRegions.m_act);
    addLogic(NBA, logicRegions.m_nba);
    addLogic(OBSERVED, logicRegions.m_obs);
    addLogic(REACTIVE, logicRegions.m_react);

    if (!proxyOrder.empty()) {
        ensureIfaceVscps();
        for (const AstVar* const memberp : proxyOrder) {
            const auto it = ifaceVscps.find(memberp);
            if (it == ifaceVscps.end()) continue;
            const auto wrIt = proxyWr.find(memberp);
            const auto rdIt = proxyRd.find(memberp);
            SchedReplicateVarVertex* const wrp = wrIt != proxyWr.end() ? wrIt->second : nullptr;
            SchedReplicateVarVertex* const rdp = rdIt != proxyRd.end() ? rdIt->second : nullptr;
            for (AstVarScope* const vscp : it->second) {
                SchedReplicateVarVertex* const vvtxp = getVarVertex(vscp);
                if (wrp) addEdge(wrp, vvtxp);
                if (rdp) addEdge(vvtxp, rdp);
            }
        }
    }

    return graphp;
}

void propagateDrivingRegions(SchedReplicateVertex* vtxp) {
    // Note: The graph is always acyclic, so the recursion will terminate

    // Nothing to do if already visited
    if (vtxp->user()) return;

    // Compute union of driving regions of all inputs
    uint8_t drivingRegions = 0;
    for (V3GraphEdge& edge : vtxp->inEdges()) {
        SchedReplicateVertex* const srcp = edge.fromp()->as<SchedReplicateVertex>();
        propagateDrivingRegions(srcp);
        drivingRegions |= srcp->drivingRegions();
    }

    // Add any new driving regions
    vtxp->addDrivingRegions(drivingRegions);

    // Mark as visited
    vtxp->user(true);
}

LogicReplicas replicate(Graph* graphp) {
    LogicReplicas result;
    for (V3GraphVertex& vtx : graphp->vertices()) {
        if (SchedReplicateLogicVertex* const lvtxp = vtx.cast<SchedReplicateLogicVertex>()) {
            const Process& process = lvtxp->process();
            const auto replicateTo = [&](ProcessList& procList) {
                procList.add({process.m_scopep, process.m_senTreep,
                              process.m_procp->cloneTree(false), process.m_implicitSen});
            };
            const uint8_t targetRegions = lvtxp->drivingRegions() & ~lvtxp->assignedRegion();
            UASSERT(!process.m_senTreep->hasClocked() || targetRegions == 0,
                    "replicating clocked logic");
            if (targetRegions & INPUT) replicateTo(result.m_ico);
            if (targetRegions & ACTIVE) replicateTo(result.m_act);
            if (targetRegions & NBA) replicateTo(result.m_nba);
            if (targetRegions & OBSERVED) replicateTo(result.m_obs);
            if (targetRegions & REACTIVE) replicateTo(result.m_react);
        }
    }
    return result;
}

}  // namespace

LogicReplicas replicateLogic(LogicRegions& logicRegionsRegions) {
    // Build the dataflow (dependency) graph
    const std::unique_ptr<Graph> graphp = buildGraph(logicRegionsRegions);
    // Dump for debug
    if (dumpGraphLevel() >= 6) graphp->dumpDotFilePrefixed("sched-replicate");
    // Propagate driving region flags
    for (V3GraphVertex& vtx : graphp->vertices()) {
        propagateDrivingRegions(vtx.as<SchedReplicateVertex>());
    }
    // Dump for debug
    if (dumpGraphLevel() >= 6) graphp->dumpDotFilePrefixed("sched-replicate-propagated");
    // Replicate the necessary logic
    return replicate(graphp.get());
}

}  // namespace V3Sched
