// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Scheduling - partitioning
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
// V3SchedPartition (and in particular V3Sched::partition) partitions all
// logic into two regions, the 'act' region contains all logic that might
// compute a clock via an update even that falls into the SystemVerilog Active
// scheduling region (that is: blocking and continuous assignments in
// particular). All other logic is assigned to the 'nba' region.
//
// To achieve this, we build a dependency graph of all logic in the design,
// and trace back from every AstSenItem through all logic that might (via an
// Active region update) feed into triggering that AstSenItem. Any such logic
// is then assigned to the 'act' region, and all other logic is assigned to
// the 'nba' region.
//
// For later practical purposes, AstAlwaysPre logic that would be assigned to
// the 'act' region is returned separately. Nevertheless, this logic is part of
// the 'act' region.
//
// For more details, please see the internals documentation.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3EmitV.h"
#include "V3Graph.h"
#include "V3Sched.h"
#include "V3Scope.h"

#include <tuple>
#include <unordered_map>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

namespace V3Sched {

namespace {

class SchedSenVertex final : public V3GraphVertex {
    VL_RTTI_IMPL(SchedSenVertex, V3GraphVertex)
    const AstSenItem* const m_senItemp;  // Sensitivity item this vertex represents

public:
    SchedSenVertex(V3Graph* graphp, const AstSenItem* senItemp)
        : V3GraphVertex{graphp}
        , m_senItemp{senItemp} {}

    // LCOV_EXCL_START // Debug code
    string name() const override {
        std::ostringstream os;
        V3EmitV::verilogForTree(const_cast<AstSenItem*>(m_senItemp), os);
        return VString::quoteBackslash(os.str());
    }
    string dotShape() const override { return "doubleoctagon"; }
    string dotColor() const override { return "red"; }
    // LCOV_EXCL_STOP
};

class SchedLogicVertex final : public V3GraphVertex {
    VL_RTTI_IMPL(SchedLogicVertex, V3GraphVertex)
    const Process& m_process;  // The process this vertex represents

public:
    SchedLogicVertex(V3Graph* graphp, const Process& process)
        : V3GraphVertex{graphp}
        , m_process{process} {}
    const Process& process() const { return m_process; }
    AstNodeProcedure* procp() const { return m_process.m_procp; }

    // LCOV_EXCL_START // Debug code
    string name() const override VL_MT_STABLE {
        return procp()->typeName() + ("\n" + procp()->fileline()->ascii());
    };
    string dotShape() const override { return "rectangle"; }
    // LCOV_EXCL_STOP
};

class SchedVarVertex final : public V3GraphVertex {
    VL_RTTI_IMPL(SchedVarVertex, V3GraphVertex)
    const AstVarScope* const m_vscp;  // Variable scope this vertex represents

public:
    SchedVarVertex(V3Graph* graphp, AstVarScope* vscp)
        : V3GraphVertex{graphp}
        , m_vscp{vscp} {}

    AstVar* varp() const { return m_vscp->varp(); }

    // LCOV_EXCL_START // Debug code
    string name() const override VL_MT_STABLE { return m_vscp->name(); }
    string dotShape() const override {
        return m_vscp->scopep()->isTop() && m_vscp->varp()->isNonOutput() ? "invhouse" : "ellipse";
    }
    string dotColor() const override {
        return m_vscp->scopep()->isTop() && m_vscp->varp()->isNonOutput() ? "green" : "black";
    }
    // LCOV_EXCL_STOP
};

class SchedGraphBuilder final {
    // NODE STATE
    // AstVarScope::user1p() -> SchedVarVertex
    // AstSenItem::user1p() -> SchedSenVertex
    // AstVarScope::user2() -> bool: Read of this AstVarScope triggers this logic.
    //                         Used only for hybrid logic.
    const VNUser1InUse m_user1InUse;
    const VNUser2InUse m_user2InUse;

    // STATE
    V3Graph* const m_graphp = new V3Graph;  // The dataflow graph being built
    // The vertices associated with a unique AstSenItem
    std::unordered_map<VNRef<AstSenItem>, SchedSenVertex*> m_senVertices;
    // Predicate for whether a read of the given variable triggers this block
    std::function<bool(AstVarScope*)> m_readTriggersThisLogic;
    // The DPI export trigger variable, if any
    AstVarScope* const m_dpiExportTriggerp = v3Global.rootp()->dpiExportTriggerp();
    // Interface member AstVar -> shared virtual-interface proxy VarScope
    const V3Scope::ProxyOfVar m_vifProxies = V3Scope::virtIfaceProxies(v3Global.rootp());
    // Separate write-side hub vertex per interface member (ProxyWr -> concrete -> ProxyRd)
    std::unordered_map<const AstVar*, SchedVarVertex*> m_vifProxyWr;

    SchedVarVertex* getProxyWrVertex(const AstVar* memberp, AstVarScope* proxyp) {
        SchedVarVertex*& vtxpr = m_vifProxyWr[memberp];
        if (!vtxpr) {
            vtxpr = new SchedVarVertex{m_graphp, proxyp};
            // Connect virtual writes directly to virtual reads even if no concrete instance is
            // seen
            new V3GraphEdge{m_graphp, vtxpr, getVarVertex(proxyp), 1};
        }
        return vtxpr;
    }

    SchedVarVertex* getVarVertex(AstVarScope* vscp) {
        if (!vscp->user1p()) {
            SchedVarVertex* const vtxp = new SchedVarVertex{m_graphp, vscp};
            // If this variable can be written via a DPI export, add a source edge from the
            // DPI export trigger vertex. This ensures calls to DPI exports that might write a
            // clock end up in the 'act' region.
            if (vscp->varp()->isWrittenByDpi()) {
                new V3GraphEdge{m_graphp, getVarVertex(m_dpiExportTriggerp), vtxp, 1};
            }
            vscp->user1p(vtxp);
            if (!m_vifProxies.empty()) {
                const auto it = m_vifProxies.find(vscp->varp());
                if (it != m_vifProxies.end()) {
                    AstVarScope* const proxyp = it->second;
                    new V3GraphEdge{m_graphp, getProxyWrVertex(vscp->varp(), proxyp), vtxp, 1};
                    new V3GraphEdge{m_graphp, vtxp, getVarVertex(proxyp), 1};
                }
            }
        }
        return vscp->user1u().to<SchedVarVertex*>();
    }

    SchedSenVertex* getSenVertex(AstSenItem* senItemp) {
        if (!senItemp->user1p()) {
            // There is a unique SchedSenVertex for each globally unique AstSenItem. Multiple
            // AstSenTree might use the same AstSenItem (e.g.: posedge clk1 or rst, posedge clk2 or
            // rst), so we use a hash map to get the unique SchedSenVertex. (Note: This creates
            // separate vertices for ET_CHANGED and ET_HYBRID over the same expression, but that is
            // OK for now).
            const auto pair = m_senVertices.emplace(*senItemp, nullptr);
            // If it does not exist, create it
            if (pair.second) {
                // Create the vertex
                SchedSenVertex* const vtxp = new SchedSenVertex{m_graphp, senItemp};

                // Connect up the variable references
                if (senItemp->sensp()) {
                    senItemp->sensp()->foreach([&](AstVarRef* refp) {
                        new V3GraphEdge{m_graphp, getVarVertex(refp->varScopep()), vtxp, 1};
                    });
                }

                // Store back to hash map so we can find it next time
                pair.first->second = vtxp;
            }

            // Cache sensitivity vertex
            senItemp->user1p(pair.first->second);
        }
        return senItemp->user1u().to<SchedSenVertex*>();
    }

    void visitLogic(const Process& process) {
        AstNodeProcedure* const nodep = process.m_procp;
        AstSenTree* const senTreep = process.m_senTreep;

        SchedLogicVertex* const logicVtxp = new SchedLogicVertex{m_graphp, process};

        // Clocked or hybrid logic has explicit sensitivity, so add edge from sensitivity vertex
        if (!senTreep->hasCombo()) {
            senTreep->foreach([this, nodep, logicVtxp](AstSenItem* senItemp) {
                UASSERT_OBJ(senItemp->isClocked() || senItemp->isHybrid(), nodep,
                            "Non-clocked SenItem under clocked SenTree");
                V3GraphVertex* const eventVtxp = getSenVertex(senItemp);
                new V3GraphEdge{m_graphp, eventVtxp, logicVtxp, 10};
            });
        }

        // Add edges based on references
        V3Sched::util::VarScopeSet forceReadEdgeIgnores;
        V3Sched::util::collectForceReadEdgeIgnores(nodep, forceReadEdgeIgnores);
        nodep->foreach([this, logicVtxp, &forceReadEdgeIgnores](const AstVarRef* vrefp) {
            AstVarScope* const vscp = vrefp->varScopep();
            if (vrefp->access().isReadOrRW() && m_readTriggersThisLogic(vscp)
                && !forceReadEdgeIgnores.count(vscp)) {
                new V3GraphEdge{m_graphp, getVarVertex(vscp), logicVtxp, 10};
            }
            if (vrefp->access().isWriteOrRW() && !vrefp->varp()->ignoreSchedWrite()) {
                SchedVarVertex* const wrVtxp
                    = vrefp->varp()->vifProxyForp()
                          ? getProxyWrVertex(vrefp->varp()->vifProxyForp(), vscp)
                          : getVarVertex(vscp);
                new V3GraphEdge{m_graphp, logicVtxp, wrVtxp, 10};
            }
        });

        // If the logic calls a 'context' DPI import, it might fire the DPI Export trigger
        if (m_dpiExportTriggerp) {
            nodep->foreach([this, logicVtxp](const AstCCall* callp) {
                if (!callp->funcp()->dpiImportWrapper()) return;
                if (!callp->funcp()->dpiContext()) return;
                new V3GraphEdge{m_graphp, logicVtxp, getVarVertex(m_dpiExportTriggerp), 10};
            });
        }
    }

    SchedGraphBuilder(const ProcessList& clockedLogic, const ProcessList& combinationalLogic,
                      const ProcessList& hybridLogic) {
        // Build the data flow graph
        const auto iter = [this](const ProcessList& procList) {
            for (const Process& process : procList) {
                AstNodeProcedure* const procp = process.m_procp;
                AstSenTree* const senTreep = process.m_senTreep;
                UASSERT_OBJ(senTreep->hasClocked() || senTreep->hasCombo()
                                || senTreep->hasHybrid(),
                            senTreep, "Unhandled");
                UASSERT_OBJ(!VN_IS(procp, Initial), procp, "Should not need ordering");
                UASSERT_OBJ(!VN_IS(procp, InitialStatic), procp, "Should not need ordering");
                UASSERT_OBJ(!VN_IS(procp, Final), procp, "Should not need ordering");
                // Pre and Post logic are handled separately
                if (VN_IS(procp, AlwaysPre) || VN_IS(procp, AlwaysPost)) {
                    UASSERT_OBJ(senTreep->hasClocked(), procp, "Should be clocked");
                    continue;
                }
                // Mark explicit sensitivities as not triggering this logic
                if (senTreep->hasHybrid()) {
                    AstNode::user2ClearTree();
                    senTreep->foreach([](const AstVarRef* refp) {  //
                        refp->varScopep()->user2(true);
                    });
                }
                visitLogic(process);
            }
        };
        // Clocked logic is never triggered by reads
        m_readTriggersThisLogic = [](AstVarScope*) { return false; };
        iter(clockedLogic);
        // Combinational logic is always triggered by reads
        m_readTriggersThisLogic = [](AstVarScope*) { return true; };
        iter(combinationalLogic);
        // Hybrid logic is triggered by all reads, except for reads of the explicit sensitivities
        m_readTriggersThisLogic = [](AstVarScope* vscp) { return !vscp->user2(); };
        iter(hybridLogic);
    }

public:
    // Build the dataflow graph for partitioning
    static std::unique_ptr<V3Graph> build(const ProcessList& clockedLogic,
                                          const ProcessList& combinationalLogic,
                                          const ProcessList& hybridLogic) {
        const SchedGraphBuilder visitor{clockedLogic, combinationalLogic, hybridLogic};
        return std::unique_ptr<V3Graph>{visitor.m_graphp};
    }
};

void colorActiveRegion(V3Graph& graph) {
    // Work queue for depth first traversal
    std::vector<V3GraphVertex*> queue{};

    // Trace from all SchedSenVertex
    for (V3GraphVertex& vtx : graph.vertices()) {
        if (const auto activeEventVtxp = vtx.cast<SchedSenVertex>()) {
            queue.push_back(activeEventVtxp);
        }
    }

    // Depth first traversal
    while (!queue.empty()) {
        // Pop next work item
        V3GraphVertex& vtx = *queue.back();
        queue.pop_back();
        // If not first encounter, move on
        if (vtx.color() != 0) continue;

        // Mark vertex as being in active region
        vtx.color(1);

        // Enqueue all parent vertices that feed this vertex.
        for (V3GraphEdge& edge : vtx.inEdges()) queue.push_back(edge.fromp());

        // Mark top level ports that drive a sensitivity list
        if (SchedVarVertex* const vvtxp = vtx.cast<SchedVarVertex>()) {
            AstVar* const varp = vvtxp->varp();
            if (varp->isPrimaryIO()) varp->setPrimaryClock();
        }

        // If this is a logic vertex, also enqueue all variable vertices that are driven from this
        // logic. This will ensure that if a variable is set in the active region, then all
        // settings of that variable will be in the active region.
        if (vtx.is<SchedLogicVertex>()) {
            for (V3GraphEdge& edge : vtx.outEdges()) {
                UASSERT(edge.top()->is<SchedVarVertex>(), "Should be var vertex");
                queue.push_back(edge.top());
            }
        }
    }
}

}  // namespace

LogicRegions partition(LogicClasses& logicClasses) {
    UINFO(2, __FUNCTION__ << ":");

    // All of these classes are moved to the result
    ProcessList clockedLogic = std::move(logicClasses.m_clocked);
    const ProcessList combinationalLogic = std::move(logicClasses.m_comb);
    const ProcessList hybridLogic = std::move(logicClasses.m_hybrid);

    // Build the graph
    const std::unique_ptr<V3Graph> graphp
        = SchedGraphBuilder::build(clockedLogic, combinationalLogic, hybridLogic);
    if (dumpGraphLevel() >= 6) graphp->dumpDotFilePrefixed("sched");

    // Partition into Active and NBA regions
    colorActiveRegion(*(graphp.get()));
    if (dumpGraphLevel() >= 6) graphp->dumpDotFilePrefixed("sched-partitioned", true);

    LogicRegions result;
    result.m_obs = std::move(logicClasses.m_observed);
    result.m_react = std::move(logicClasses.m_reactive);

    for (V3GraphVertex& vtx : graphp->vertices()) {
        if (const auto lvtxp = vtx.cast<SchedLogicVertex>()) {
            // Move to 'act'/'nba' based on coloring by default ...
            bool toAct = lvtxp->color();
            // ... however, if a #0 delay is possible, then the 'inact' region is required,
            // in which case **EVERYTHING** that is not a Post block needs to go to 'act'.
            // This severely limits downstream optimizations (e.g. V3LifePost), and severely
            // reduces available parallelism in 'nba' for multi-threaded execution.
            if (v3Global.usesZeroDelay() && !VN_IS(lvtxp->procp(), AlwaysPost)) toAct = true;
            ProcessList& procList = toAct ? result.m_act : result.m_nba;
            procList.add(lvtxp->process());
        }
    }

    // Partition the Pre logic
    {
        const VNUser1InUse user1InUse;  // AstVarScope::user1() -> bool: read in Active region
        const VNUser2InUse user2InUse;  // AstVarScope::user2() -> bool: written in Active region

        const auto markVars = [](AstNode* nodep) {
            nodep->foreach([](const AstNodeVarRef* vrefp) {
                AstVarScope* const vscp = vrefp->varScopep();
                if (vrefp->access().isReadOrRW()) vscp->user1(true);
                if (vrefp->access().isWriteOrRW() && !vrefp->varp()->ignoreSchedWrite())
                    vscp->user2(true);
            });
        };

        for (const Process& process : result.m_act) {
            markVars(process.m_senTreep);
            markVars(process.m_procp);
        }

        // AstAlwaysPre and AstAlwaysPost only appear in clocked logic
        for (Process& process : clockedLogic) {
            AstNodeProcedure* const nodep = process.m_procp;
            if (AstAlwaysPre* const logicp = VN_CAST(nodep, AlwaysPre)) {
                bool toActiveRegion = false;
                logicp->foreach([&](const AstNodeVarRef* vrefp) {
                    AstVarScope* const vscp = vrefp->varScopep();
                    if (vrefp->access().isReadOnly()) {
                        // Variable only read in Pre, and is written in active region
                        if (vscp->user2()) toActiveRegion = true;
                    } else {
                        // Variable written in Pre, and referenced in active region
                        if (vscp->user1() || vscp->user2()) toActiveRegion = true;
                    }
                });
                ProcessList& procList = toActiveRegion ? result.m_pre : result.m_nba;
                procList.add(std::move(process));
            } else if (VN_IS(nodep, AlwaysPost)) {
                result.m_nba.add(std::move(process));
            }
        }
    }

    return result;
}

}  // namespace V3Sched
