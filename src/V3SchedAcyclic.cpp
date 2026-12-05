// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Scheduling - break combinational cycles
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
// Combinational loops are broken by the introduction of instances of the
// 'hybrid' logic. Hybrid logic is like combinational logic, but also has
// explicit sensitivities. Any explicit sensitivity of hybrid logic suppresses
// the implicit sensitivity of the logic on the same variable. This enables us
// to cut combinational logic loops and perform ordering as if the logic is
// acyclic.  See the internals documentation for more details.
//
// To achieve this we build a dependency graph of all combinational logic in
// the design, and then breaks all combinational cycles by converting all
// combinational logic that consumes a variable driven via a 'back-edge' into
// hybrid logic. Here back-edge' just means a graph edge that points from a
// higher rank vertex to a lower rank vertex in some consistent ranking of
// the directed graph. Variables driven via a back-edge in the dependency
// graph are marked, and all combinational logic that depends on such
// variables is converted into hybrid logic, with the back-edge driven
// variables listed as explicit 'changed' sensitivities.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3EmitV.h"
#include "V3File.h"
#include "V3Graph.h"
#include "V3Sched.h"
#include "V3Scope.h"
#include "V3SenTree.h"
#include "V3Stats.h"

#include <map>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

namespace V3Sched {

namespace {

// ##############################################################################
//  Data structures (graph types)

class SchedAcyclicLogicVertex final : public V3GraphVertex {
    VL_RTTI_IMPL(SchedAcyclicLogicVertex, V3GraphVertex)
    const Process& m_process;  // The process this vertex represents

public:
    SchedAcyclicLogicVertex(V3Graph* graphp, const Process& process)
        : V3GraphVertex{graphp}
        , m_process{process} {}
    V3GraphVertex* clone(V3Graph* graphp) const override {
        return new SchedAcyclicLogicVertex{graphp, m_process};
    }

    const Process& process() const { return m_process; }
    AstNodeProcedure* procp() const { return m_process.m_procp; }

    // LCOV_EXCL_START // Debug code
    string name() const override VL_MT_STABLE { return procp()->fileline()->ascii(); };
    string dotShape() const override { return "rectangle2"; }
    // LCOV_EXCL_STOP
};

class SchedAcyclicVarVertex final : public V3GraphVertex {
    VL_RTTI_IMPL(SchedAcyclicVarVertex, V3GraphVertex)
    AstVarScope* const m_vscp;  // The AstVarScope this vertex represents
    const bool m_isProxy;  // Hub vertex for virtual-interface accesses (not cuttable)

public:
    SchedAcyclicVarVertex(V3Graph* graphp, AstVarScope* vscp, bool isProxy = false)
        : V3GraphVertex{graphp}
        , m_vscp{vscp}
        , m_isProxy{isProxy} {}
    AstVarScope* vscp() const { return m_vscp; }
    AstVar* varp() const { return m_vscp->varp(); }
    bool isProxy() const { return m_isProxy; }
    V3GraphVertex* clone(V3Graph* graphp) const override {
        return new SchedAcyclicVarVertex{graphp, vscp(), m_isProxy};
    }

    // LCOV_EXCL_START // Debug code
    string name() const override VL_MT_STABLE { return m_vscp->name(); }
    string dotShape() const override { return "ellipse"; }
    string dotColor() const override { return "blue"; }
    // LCOV_EXCL_STOP
};

class Graph final : public V3Graph {
    string loopsVertexCb(V3GraphVertex* vtxp) override {
        if (SchedAcyclicLogicVertex* const lvtxp = vtxp->cast<SchedAcyclicLogicVertex>()) {
            AstNode* const procp = lvtxp->procp();
            std::string logicName = procp->prettyTypeNameQ();
            if (const AstAlways* const alwaysp = VN_CAST(procp, Always)) {
                if (alwaysp->keyword() == VAlwaysKwd::CONT_ASSIGN) {
                    logicName = "ASSIGNW";  // Keep using historiacl name until we have better
                }
            }
            return procp->fileline()->warnOther() + "     Example path: " + logicName + "\n";
        } else {
            SchedAcyclicVarVertex* const vvtxp = vtxp->as<SchedAcyclicVarVertex>();
            AstVarScope* const vscp = vvtxp->vscp();
            return vscp->fileline()->warnOther() + "     Example path: " + vscp->prettyName()
                   + "\n";
        }
    }
};

//##############################################################################
// Algorithm implementation

std::unique_ptr<Graph> buildGraph(const ProcessList& procList) {
    std::unique_ptr<Graph> graphp{new Graph};

    // AstVarScope::user1() -> VarVertx
    const VNUser1InUse user1InUse;
    const auto getVarVertex = [&](AstVarScope* vscp) {
        if (!vscp->user1p()) vscp->user1p(new SchedAcyclicVarVertex{graphp.get(), vscp});
        return vscp->user1u().to<SchedAcyclicVarVertex*>();
    };

    const auto addEdge = [&](V3GraphVertex* fromp, V3GraphVertex* top, int weight, bool cuttable) {
        new V3GraphEdge{graphp.get(), fromp, top, weight, cuttable};
    };

    // Separate write-side and read-side hub vertices per interface member accessed via virtual
    // interfaces, forming a 3-layer DAG (ProxyWr -> concrete instances -> ProxyRd) in O(S + N).
    std::unordered_map<const AstVar*, SchedAcyclicVarVertex*> proxyWr;
    std::unordered_map<const AstVar*, SchedAcyclicVarVertex*> proxyRd;
    std::vector<const AstVar*> proxyOrder;  // Deterministic iteration order
    const auto getProxyVertex
        = [&](std::unordered_map<const AstVar*, SchedAcyclicVarVertex*>& map,
              const std::unordered_map<const AstVar*, SchedAcyclicVarVertex*>& otherMap,
              const AstVar* memberp, AstVarScope* proxyp) -> SchedAcyclicVarVertex* {
        const auto pair = map.emplace(memberp, nullptr);
        if (pair.second) {
            if (!otherMap.count(memberp)) proxyOrder.push_back(memberp);
            pair.first->second
                = new SchedAcyclicVarVertex{graphp.get(), proxyp, /*isProxy:*/ true};
        }
        return pair.first->second;
    };

    for (const Process& process : procList) {
        AstNodeProcedure* const nodep = process.m_procp;
        UASSERT_OBJ(process.m_senTreep->hasCombo(), nodep, "Not combinational logic");
        // Can safely ignore Postponed as we generate them all
        if (VN_IS(nodep, AlwaysPostponed)) continue;

        SchedAcyclicLogicVertex* const lvtxp = new SchedAcyclicLogicVertex{graphp.get(), process};
        const VNUser2InUse user2InUse;
        const VNUser3InUse user3InUse;

        nodep->foreach([&](AstVarRef* refp) {
            AstVarScope* const vscp = refp->varScopep();
            if (const AstVar* const memberp = vscp->varp()->vifProxyForp()) {
                // Proxy edges are non-cuttable so cuts always land on concrete signals
                if (refp->access().isWriteOrRW() && !vscp->user2SetOnce()) {
                    addEdge(lvtxp, getProxyVertex(proxyWr, proxyRd, memberp, vscp), 1, false);
                }
                if (refp->access().isReadOrRW() && !vscp->user3SetOnce()
                    && process.m_implicitSen.count(vscp)) {
                    addEdge(getProxyVertex(proxyRd, proxyWr, memberp, vscp), lvtxp, 1, false);
                }
                return;
            }
            SchedAcyclicVarVertex* const vvtxp = getVarVertex(vscp);
            // We want to cut the narrowest signals
            const int weight = vscp->width() / 8 + 1;
            // If written, add logic -> var edge
            if (refp->access().isWriteOrRW() && !refp->varp()->ignoreSchedWrite()
                && !vscp->user2SetOnce())
                addEdge(lvtxp, vvtxp, weight, true);
            // If read, add var -> logic edge
            if (refp->access().isReadOrRW() && !vscp->user3SetOnce()
                && process.m_implicitSen.count(vscp))
                addEdge(vvtxp, lvtxp, weight, true);
        });
    }

    if (!proxyOrder.empty()) {
        const V3Scope::VarScopesOfVar ifaceVscps = V3Scope::virtIfaceVscps(v3Global.rootp());
        for (const AstVar* const memberp : proxyOrder) {
            const auto it = ifaceVscps.find(memberp);
            if (it == ifaceVscps.end()) continue;
            const auto wrIt = proxyWr.find(memberp);
            const auto rdIt = proxyRd.find(memberp);
            SchedAcyclicVarVertex* const wrp = wrIt != proxyWr.end() ? wrIt->second : nullptr;
            SchedAcyclicVarVertex* const rdp = rdIt != proxyRd.end() ? rdIt->second : nullptr;
            for (AstVarScope* const vscp : it->second) {
                SchedAcyclicVarVertex* const vvtxp = getVarVertex(vscp);
                const int weight = vscp->width() / 8 + 1;
                if (wrp) addEdge(wrp, vvtxp, 1, false);
                // Concrete -> ProxyRd is cuttable so virtual-only cycles can cut the concrete var
                if (rdp) addEdge(vvtxp, rdp, weight, true);
            }
        }
    }

    return graphp;
}

void removeNonCyclic(Graph* graphp) {
    // Work queue
    std::vector<V3GraphVertex*> queue;

    const auto enqueue = [&](V3GraphVertex* vtxp) {
        if (vtxp->user()) return;  // Already in queue
        vtxp->user(1);
        queue.push_back(vtxp);
    };

    // Start with vertices with no inputs or outputs
    for (V3GraphVertex& vtx : graphp->vertices()) {
        if (vtx.inEmpty() || vtx.outEmpty()) enqueue(&vtx);
    }

    // Iterate while we still have candidates
    while (!queue.empty()) {
        // Pop next candidate
        V3GraphVertex* const vtxp = queue.back();
        queue.pop_back();
        vtxp->user(0);  // No longer in queue

        if (vtxp->inEmpty()) {
            // Enqueue children for consideration, remove out edges, and delete this vertex
            for (V3GraphEdge* const edgep : vtxp->outEdges().unlinkable()) {
                enqueue(edgep->top());
                VL_DO_DANGLING(edgep->unlinkDelete(), edgep);
            }
            VL_DO_DANGLING(vtxp->unlinkDelete(graphp), vtxp);
        } else if (vtxp->outEmpty()) {
            // Enqueue parents for consideration, remove in edges, and delete this vertex
            for (V3GraphEdge* const edgep : vtxp->inEdges().unlinkable()) {
                enqueue(edgep->fromp());
                VL_DO_DANGLING(edgep->unlinkDelete(), edgep);
            }
            VL_DO_DANGLING(vtxp->unlinkDelete(graphp), vtxp);
        }
    }
}

// Has this VarVertex been cut? (any edges in or out has been cut)
bool isCut(const SchedAcyclicVarVertex* vtxp) {
    for (const V3GraphEdge& edge : vtxp->inEdges()) {
        if (edge.weight() == 0) return true;
    }
    for (const V3GraphEdge& edge : vtxp->outEdges()) {
        if (edge.weight() == 0) return true;
    }
    return false;
}

std::vector<SchedAcyclicVarVertex*> findCutVertices(Graph* graphp) {
    // List of cut vertices being computed here
    std::vector<SchedAcyclicVarVertex*> result;
    const VNUser1InUse user1InUse;  // bool: already added to result

    // Statistics
    size_t nCyclicVtxs = 0;  // Number of vertices that are part of an SCC (cycle)
    size_t nCyclicVars = 0;  // Number of variables that are part of an SCC (cycle)
    std::unordered_set<uint32_t> sccs;  // Unique SCC colors

    for (V3GraphVertex& vtx : graphp->vertices()) {
        if (!vtx.color()) continue;  // Not part of an SCC (cycle), can ignore
        ++nCyclicVtxs;
        if (SchedAcyclicVarVertex* const vvtxp = vtx.cast<SchedAcyclicVarVertex>()) {
            if (vvtxp->isProxy()) continue;
            ++nCyclicVars;
            if (!vvtxp->vscp()->user1SetOnce() && isCut(vvtxp)) result.push_back(vvtxp);
        }
        // Don't bother counting if not dumping statistics
        if (v3Global.opt.stats()) sccs.insert(vtx.color());
    }

    V3Stats::addStat("Scheduling, Cycles, cyclic variables", nCyclicVars);
    V3Stats::addStat("Scheduling, Cycles, cyclic logic blocks", nCyclicVtxs - nCyclicVars);
    V3Stats::addStat("Scheduling, Cycles, unique SCCs", sccs.size());
    V3Stats::addStat("Scheduling, Cycles, cut variables", result.size());

    return result;
}

void resetEdgeWeights(const std::vector<SchedAcyclicVarVertex*>& cutVertices) {
    for (SchedAcyclicVarVertex* const vvtxp : cutVertices) {
        for (V3GraphEdge& e : vvtxp->inEdges()) e.weight(1);
        for (V3GraphEdge& e : vvtxp->outEdges()) e.weight(1);
    }
}

// A VarVertex together with its fanout
using Candidate = std::pair<SchedAcyclicVarVertex*, unsigned>;

// Gather all splitting candidates that are in the same SCC as the given vertex
void gatherSCCCandidates(V3GraphVertex* vtxp, std::vector<Candidate>& candidates) {
    if (vtxp->user()) return;  // Already done
    vtxp->user(true);

    if (SchedAcyclicVarVertex* const vvtxp = vtxp->cast<SchedAcyclicVarVertex>()) {
        AstVar* const varp = vvtxp->varp();
        const string name = varp->prettyName();
        if (!varp->user3SetOnce()  // Only consider each AstVar once
            && varp->width() != 1  // Ignore 1-bit signals (they cannot be split further)
            && name.find("__Vdly") == string::npos  // Ignore internal signals
            && name.find("__Vcell") == string::npos) {
            // Also compute the fanout of this vertex
            const unsigned fanout = vtxp->outEdges().size();
            candidates.emplace_back(vvtxp, fanout);
        }
    }

    // Iterate through all the vertices within the same strongly connected component (same color)
    for (V3GraphEdge& edge : vtxp->outEdges()) {
        V3GraphVertex* const top = edge.top();
        if (top->color() == vtxp->color()) gatherSCCCandidates(top, candidates);
    }
    for (V3GraphEdge& edge : vtxp->inEdges()) {
        V3GraphVertex* const fromp = edge.fromp();
        if (fromp->color() == vtxp->color()) gatherSCCCandidates(fromp, candidates);
    }
}

// Find all variables in a loop (SCC) that are candidates for splitting to break loops.
std::string reportLoopVars(FileLine* /*warnFl*/, Graph* graphp, SchedAcyclicVarVertex* vvtxp) {
    std::ostringstream ss;
    // Vector of variables in UNOPTFLAT loop that are candidates for splitting.
    std::vector<Candidate> candidates;
    {
        // AstNode::user3 is used to mark if we have done a particular variable.
        // V3GraphVertex::user is used to mark if we have seen this vertex before.
        const VNUser3InUse user3InUse;
        graphp->userClearVertices();
        gatherSCCCandidates(vvtxp, candidates);
        graphp->userClearVertices();
    }

    // Possible we only have candidates the user cannot do anything about, so don't bother them.
    if (candidates.empty()) return "";

    // There may be a very large number of candidates, so only report up to 10 of the "most
    // important" signals.
    unsigned splittable = 0;
    const auto reportFirst10
        = [&](std::function<bool(const Candidate&, const Candidate&)> less) -> string {
        std::stable_sort(candidates.begin(), candidates.end(), less);
        std::ostringstream ss2;
        for (size_t i = 0; i < 10; i++) {
            if (i == candidates.size()) break;
            const Candidate& candidate = candidates[i];
            AstVar* const varp = candidate.first->varp();

            ss2 << V3Error::warnMore() << "    " << varp->fileline() << ' ' << varp->prettyName()
                << ", width " << std::dec << varp->width() << ", circular fanout "
                << candidate.second;
            if (!varp->cannotSplitKindReason()) {
                ss2 << ", can split_var";
                ++splittable;
            }
            ss2 << '\n';
        }
        return ss2.str();
    };

    // Widest variables
    ss << V3Error::warnMore() << "... Widest variables candidate to splitting:\n"
       << reportFirst10([](const Candidate& a, const Candidate& b) {
              return a.first->varp()->width() > b.first->varp()->width();
          });

    // Highest fanout
    ss << V3Error::warnMore() << "... Candidates with the highest fanout:\n"
       << reportFirst10([](const Candidate& a, const Candidate& b) {  //
              return a.second > b.second;
          });

    if (splittable) {
        ss << V3Error::warnMore()
           << "... Suggest add /*verilator split_var*/ to appropriate variables above.\n";
    }
    V3Stats::addStat("Scheduling, split_var, candidates", splittable);
    return ss.str();
}

bool followNonProxy(const V3GraphEdge* edgep) {
    const auto isProxy = [](const V3GraphVertex* vtxp) {
        const SchedAcyclicVarVertex* const vvtxp = vtxp->cast<const SchedAcyclicVarVertex>();
        return vvtxp && vvtxp->isProxy();
    };
    return !isProxy(edgep->fromp()) && !isProxy(edgep->top());
}

void reportCycles(Graph* graphp, const std::vector<SchedAcyclicVarVertex*>& cutVertices) {
    // Recompute SCCs ignoring conservative virtual-interface proxy edges so cycles that only
    // exist due to virtual-interface aliasing are still broken without a fatal UNOPTFLAT warning
    graphp->stronglyConnected(&followNonProxy);

    for (SchedAcyclicVarVertex* vvtxp : cutVertices) {
        if (!vvtxp->color()) continue;
        AstVarScope* const vscp = vvtxp->vscp();
        FileLine* const flp = vscp->fileline();

        // First v3warn not inside warnIsOff so we can see the suppressions with --debug
        if (flp->warnIsOff(V3ErrorCode::UNOPTFLAT)) {
            // First v3warn not inside warnIsOff so we can see the suppressions with --debug
            vscp->v3warn(UNOPTFLAT, "Signal unoptimizable: Circular combinational logic: "
                                        << vscp->prettyNameQ());
        } else {
            vscp->v3warn(UNOPTFLAT, "Signal unoptimizable: Circular combinational logic: "
                                        << vscp->prettyNameQ() << '\n'
                                        << vscp->warnContextPrimary()
                                        << V3Error::warnAdditionalInfo()
                                        // Calls Graph::loopsVertexCb
                                        << graphp->reportLoops(&followNonProxy, vvtxp)
                                        // Report candidate variables for splitting
                                        << (v3Global.opt.reportUnoptflat()
                                                ? reportLoopVars(vscp->fileline(), graphp, vvtxp)
                                                : ""));
            // Complain just once
            flp->modifyWarnOff(V3ErrorCode::UNOPTFLAT, true);
            // Create a subgraph for the UNOPTFLAT loop
            if (v3Global.opt.reportUnoptflat()) {
                V3Graph loopGraph;
                graphp->subtreeLoops(&followNonProxy, vvtxp, &loopGraph);
                loopGraph.dumpDotFilePrefixedAlways("unoptflat");
            }
        }
    }
}

void dumpSccs(V3Graph* graphp) {
    // Map from SCC color to vertices in that SCC
    std::map<uint32_t, std::vector<V3GraphVertex*>> scc2Vtxps;

    // Gather all vertices in each SCC
    for (V3GraphVertex& vtx : graphp->vertices()) {
        if (!vtx.color()) continue;
        scc2Vtxps[vtx.color()].push_back(&vtx);
    }

    // Dump Verilog for each SCC into separate files
    for (const auto& pair : scc2Vtxps) {
        const uint32_t color = pair.first;
        const std::vector<V3GraphVertex*>& vtxps = pair.second;

        // Open dump file
        const std::string fname
            = v3Global.debugFilename("sched_scc_" + std::to_string(color) + ".v");
        const std::unique_ptr<std::ofstream> ofp{V3File::new_ofstream(fname)};
        if (ofp->fail()) v3fatal("Can't write file: " << fname);

        // Write header
        *ofp << "// SCC " << color << ", size: " << vtxps.size() << "\n\n";

        // Dump variables
        *ofp << "//////////////////////////////////////////////////////////////////////\n";
        *ofp << "// Variables\n";
        *ofp << "//////////////////////////////////////////////////////////////////////\n";
        *ofp << "\n";
        for (V3GraphVertex* vtxp : vtxps) {
            const SchedAcyclicVarVertex* const vvtxp = vtxp->cast<SchedAcyclicVarVertex>();
            if (!vvtxp) continue;
            AstVarScope* const vscp = vvtxp->vscp();
            *ofp << "// " << vscp->fileline()->ascii() << "\n";
            *ofp << "// " << vscp->prettyName() << "\n";
            V3EmitV::debugVerilogForTree(vscp->varp(), *ofp);
            *ofp << "\n";
        }

        // Dump logic
        *ofp << "\n";
        *ofp << "//////////////////////////////////////////////////////////////////////\n";
        *ofp << "// Logic\n";
        *ofp << "//////////////////////////////////////////////////////////////////////\n";
        *ofp << "\n";
        for (V3GraphVertex* vtxp : vtxps) {
            const SchedAcyclicLogicVertex* const lvtxp = vtxp->cast<SchedAcyclicLogicVertex>();
            if (!lvtxp) continue;
            *ofp << "// " << lvtxp->procp()->fileline()->ascii() << "\n";
            V3EmitV::debugVerilogForTree(lvtxp->procp(), *ofp);
            *ofp << "\n";
        }
    }
}

ProcessList fixCuts(AstNetlist* netlistp, ProcessList& combinationalLogic,
                    const std::vector<SchedAcyclicVarVertex*>& cutVertices) {
    const VNUser1InUse user1InUse;  // AstNodeProcedure::user1() -> bool: in 'lvtxps'

    // For all logic that reads a cut vertex, build a map from logic -> list of cut AstVarScope
    // they read. Also build a vector of the involved logic for deterministic results.
    std::unordered_map<SchedAcyclicLogicVertex*, std::vector<AstVarScope*>> lvtx2Cuts;
    std::vector<SchedAcyclicLogicVertex*> lvtxps;
    for (SchedAcyclicVarVertex* const vvtxp : cutVertices) {
        for (V3GraphEdge& edge : vvtxp->outEdges()) {
            if (SchedAcyclicLogicVertex* const lvtxp
                = edge.top()->cast<SchedAcyclicLogicVertex>()) {
                if (!lvtxp->procp()->user1SetOnce()) lvtxps.push_back(lvtxp);
                lvtx2Cuts[lvtxp].push_back(vvtxp->vscp());
            } else {
                // Propagate the cut through a virtual-interface read proxy to its consumers
                const SchedAcyclicVarVertex* const proxyp
                    = edge.top()->as<SchedAcyclicVarVertex>();
                UASSERT_OBJ(proxyp->isProxy(), proxyp->vscp(), "Expected proxy vertex");
                for (const V3GraphEdge& pedge : proxyp->outEdges()) {
                    SchedAcyclicLogicVertex* const lvtxp
                        = pedge.top()->as<SchedAcyclicLogicVertex>();
                    if (!lvtxp->procp()->user1SetOnce()) lvtxps.push_back(lvtxp);
                    lvtx2Cuts[lvtxp].push_back(vvtxp->vscp());
                }
            }
        }
    }

    // Make the logic reading cut vertices use a hybrid sensitivity (combinational, but with some
    // explicit additional triggers on the cut variables)
    ProcessList result;
    SenTreeFinder finder{netlistp};
    const VNUser2InUse user2InUse;  // AstVarScope::user2() -> bool: already added to senItemsp
    for (SchedAcyclicLogicVertex* const lvtxp : lvtxps) {
        Process process = lvtxp->process();
        FileLine* const flp = process.m_procp->fileline();
        // Build the hybrid sensitivity list. Its explicit sensitivities are no longer implicit.
        AstNode::user2ClearTree();
        AstSenItem* senItemsp = nullptr;
        for (AstVarScope* const vscp : lvtx2Cuts[lvtxp]) {
            if (vscp->user2SetOnce()) continue;
            AstVarRef* const refp = new AstVarRef{flp, vscp, VAccess::READ};
            AstSenItem* const nextp = new AstSenItem{flp, VEdgeType::ET_HYBRID, refp};
            senItemsp = AstNode::addNext(senItemsp, nextp);
            process.m_implicitSen.erase(vscp);
        }
        AstSenTree* const senTreep = new AstSenTree{flp, senItemsp};
        // Add logic to result with new sensitivity
        process.m_senTreep = finder.getSenTree(senTreep);
        result.add(std::move(process));
        // SenTreeFinder::getSenTree clones, so clean up
        VL_DO_DANGLING(senTreep->deleteTree(), senTreep);
    }

    // Keep the rest of the combinational logic
    ProcessList remaining;
    for (Process& process : combinationalLogic) {
        if (!process.m_procp->user1()) remaining.add(std::move(process));
    }
    combinationalLogic = std::move(remaining);

    return result;
}

}  // namespace

void breakCycles(AstNetlist* netlistp, LogicClasses& logicClasses) {
    // Build the dataflow (dependency) graph
    const std::unique_ptr<Graph> graphp = buildGraph(logicClasses.m_comb);

    // Remove nodes that don't form part of a cycle
    removeNonCyclic(graphp.get());

    // Nothing to do if no cycles, yay!
    if (graphp->empty()) return;

    // Dump for debug
    if (dumpGraphLevel() >= 6) graphp->dumpDotFilePrefixed("sched-comb-cycles");

    // Make graph acyclic by cutting some edges. Note: This also colors strongly connected
    // components which reportCycles uses to print each SCCs separately.
    // TODO: A more optimal algorithm that cuts by removing/marking VarVertex vertices is possible
    //       Search for "Feedback vertex set" (current algorithm is "Feedback arc set")
    graphp->acyclic(&V3GraphEdge::followAlwaysTrue);

    // Find all cut vertices
    const std::vector<SchedAcyclicVarVertex*> cutVertices = findCutVertices(graphp.get());

    // Reset edge weights for reporting
    resetEdgeWeights(cutVertices);

    // Report warnings/diagnostics
    reportCycles(graphp.get(), cutVertices);

    // Debug dump
    if (dumpLevel() >= 6) dumpSccs(graphp.get());

    // Fix cuts by converting dependent logic to use hybrid sensitivities
    logicClasses.m_hybrid = fixCuts(netlistp, logicClasses.m_comb, cutVertices);
}

}  // namespace V3Sched
