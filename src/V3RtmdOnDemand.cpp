// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Run the logic only needed by the RTMD on demand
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
// V3RtmdOnDemand's Transformations:
//
// Finds logic that only computes values read via the run time model
// descriptors. Such logic can be evaluated on demand.
//
// Builds a bipartite graph of processes and the variables they read and
// write, encoding how values flow between them. Marks the logic the
// simulation outcome depends on as non optimizable:
// - processes with side effects
// - variables visible outside the model
// - all logic these depend on.
//
// Logic only the descriptors depend on is then either:
//  - Sequential, if it might hold state between evaluations (e.g. a latch,
//    or an unused flop), or is otherwise unsafe to defer. It still runs on
//    every evaluation, but only when VerilatedContext::calcUnusedSigs(true)
//    is used.
//  - Combinational otherwise. It is flagged with
//    AstNodeProcedure::rtmdOnlyComb, to run only when accessed via the
//    RTMD at runtime.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Cfg.h"
#include "V3Graph.h"
#include "V3Rtmd.h"
#include "V3Sched.h"
#include "V3StaticPrefix.h"
#include "V3Stats.h"

#include <memory>
#include <unordered_map>
#include <unordered_set>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Runs the logic only computing values read through the RTMD on demand

class RtmdOnDemandVisitor final : public VNVisitorConst {
    // TYPES
    // Grains of some variables (see AstNodeDType::grains())
    using VarGrains = std::unordered_map<AstVarScope*, VIntervalSet<uint64_t>>;

    // Vertex flags
    enum Flag : uint8_t {
        NOOPT = 1 << 0,  // Do not optimize, e.g. affects the simulation
        NCOMB = 1 << 1,  // Affects values read via the RTMD, not purely combinational
        RTMD = 1 << 2,  // Affects values read via the RTMD
    };

    // Vertex of the graph
    class Vertex VL_NOT_FINAL : public V3GraphVertex {
        VL_RTTI_IMPL(Vertex, V3GraphVertex)
        uint8_t m_flags = 0;  // The flags set

    public:
        explicit Vertex(V3Graph* graphp)
            : V3GraphVertex{graphp} {}
        bool hasFlag(Flag flag) const { return m_flags & flag; }
        void setFlag(Flag flag) { m_flags |= flag; }
    };

    // Vertex of a variable
    class VarVertex final : public Vertex {
        VL_RTTI_IMPL(VarVertex, Vertex)
        AstVarScope* const m_vscp;  // The variable
        const bool m_isSimpleType = isSimpleType(m_vscp->dtypep());  // Of a simple type

        // Whether the type is simple: integral or packed, or an unpacked array or struct of these
        static bool isSimpleType(const AstNodeDType* dtypep) {
            dtypep = dtypep->skipRefp();
            if (const AstUnpackArrayDType* const arrayp = VN_CAST(dtypep, UnpackArrayDType)) {
                return isSimpleType(arrayp->subDTypep());
            }
            const AstNodeUOrStructDType* const structp = VN_CAST(dtypep, NodeUOrStructDType);
            if (structp && !structp->packed()) {
                for (const AstMemberDType* const memberp : structp->memberspList()) {
                    if (!isSimpleType(memberp->subDTypep())) return false;
                }
                return true;
            }
            return dtypep->isIntegralOrPacked();
        }

    public:
        VarVertex(V3Graph* graphp, AstVarScope* vscp)
            : Vertex{graphp}
            , m_vscp{vscp} {}
        AstVarScope* vscp() const { return m_vscp; }
        bool isSimpleType() const { return m_isSimpleType; }
        std::string name() const override VL_MT_STABLE { return m_vscp->name(); }
    };

    // Vertex of a process
    class ProcVertex final : public Vertex {
        VL_RTTI_IMPL(ProcVertex, Vertex)
        AstNode* const m_logicp;  // The procedure, or a fork in a procedure running once
        AstActive* const m_activep;  // The AstActive holding the logic
        std::unique_ptr<VarGrains> m_writtenp;  // Grains written, computed on first use
        // Only accesses variables of simple types, and reads nothing else, e.g. $time
        bool m_canEvalOnDemand = true;

    public:
        ProcVertex(V3Graph* graphp, AstNode* logicp, AstActive* activep)
            : Vertex{graphp}
            , m_logicp{logicp}
            , m_activep{activep} {}
        AstNodeProcedure* procp() const { return VN_AS(m_logicp, NodeProcedure); }
        AstActive* activep() const { return m_activep; }
        bool canEvalOnDemand() const { return m_canEvalOnDemand; }
        void clearCanEvalOnDemand() { m_canEvalOnDemand = false; }
        // Grains the logic writes, by longest static prefix
        const VarGrains& written() {
            if (!m_writtenp) {
                m_writtenp.reset(new VarGrains);
                const V3StaticPrefix staticPrefix{m_logicp};
                for (const auto& pair : staticPrefix.varRefs()) {
                    const V3StaticPrefix::Refs& refs = pair.second;
                    if (refs.m_mayWr.empty() && refs.m_mayRw.empty()) continue;
                    VIntervalSet<uint64_t>& grains = (*m_writtenp)[pair.first];
                    grains.add(refs.m_mayWr);
                    grains.add(refs.m_mayRw);
                }
            }
            return *m_writtenp;
        }
        std::string name() const override VL_MT_STABLE { return cvtToHex(m_logicp); }
    };

    // NODE STATE
    //  AstVarScope::user1p()  -> VarVertex*, vertex of the variable
    //  AstVar::user2()        -> bool, accessed through a class or virtual interface handle
    const VNUser1InUse m_user1InUse;
    const VNUser2InUse m_user2InUse;

    // STATE
    V3Graph m_graph;  // The bipartite dependency graph
    AstActive* m_activep = nullptr;  // The AstActive being visited
    ProcVertex* m_procVtxp = nullptr;  // Vertex of the process being visited
    bool m_inFunc = false;  // Visiting a function body

    // METHODS
    VarVertex* varVertex(AstVarScope* vscp) {
        if (!vscp->user1p()) {
            VarVertex* const vtxp = new VarVertex{&m_graph, vscp};
            vscp->user1p(vtxp);
            // Variables visible outside the model are not optimizable
            const AstVar* const varp = vscp->varp();
            if (varp->isPrimaryIO() || varp->isSigPublic()) vtxp->setFlag(NOOPT);
        }
        return vscp->user1u().to<VarVertex*>();
    }

    // Whether the logic is pure combinational:
    // on every path, it assigns all grains it writes before reading them (stateless)
    static bool isCombLogic(ProcVertex& procVtx) {
        // Accesses something the analysis below does not cover
        if (!procVtx.canEvalOnDemand()) return false;
        // The grains written are live on exit
        const VarGrains& written = procVtx.written();
        // Combinational if none of the grains written are live on entry
        const std::unique_ptr<CfgGraph> cfgp = CfgGraph::build(procVtx.procp()->stmtsp());
        for (const auto& pair : V3Cfg::liveVarScopes(*cfgp, written)) {
            const auto it = written.find(pair.first);
            if (it == written.end()) continue;
            const VIntervalSet<uint64_t>& liveIn = pair.second;
            if (!(liveIn.minus(it->second) == liveIn)) return false;
        }
        return true;
    }

    // Whether the logic is sensitive to a variable it writes, e.g. reading other elements of an
    // array it writes. Scheduling sees a loop through the variable, which 'rtmdcomb' cannot have.
    static bool isSelfSensitive(ProcVertex& procVtx) {
        const std::unordered_set<const AstVarScope*> sensitivities
            = V3Sched::util::computeImplicitSensitivities(procVtx.procp());
        for (const auto& pair : procVtx.written()) {
            if (sensitivities.count(pair.first)) return true;
        }
        return false;
    }

    // Whether more than one process writes some of the same grains of the variable
    static bool isMultiDriven(const VarVertex& varVtx) {
        VIntervalSet<uint64_t> written;  // Grains written by the processes seen so far
        const V3GraphVertex* prevp = nullptr;
        for (const V3GraphEdge& edge : varVtx.inEdges()) {
            // The edges from a process are adjacent, as they are added while visiting it
            if (edge.fromp() == prevp) continue;
            prevp = edge.fromp();
            const VarGrains& procWritten = edge.fromp()->as<ProcVertex>()->written();
            const auto it = procWritten.find(varVtx.vscp());
            if (it == procWritten.end()) continue;  // E.g. only out of range writes
            const VIntervalSet<uint64_t>& grains = it->second;
            if (!(grains.minus(written) == grains)) return true;
            written.add(grains);
        }
        return false;
    }

    // Propagate 'flag' backwards, to all vertices that flagged ones depend on
    void propagate(Flag flag) {
        std::vector<Vertex*> stack;
        for (V3GraphVertex& vtx : m_graph.vertices()) {
            Vertex* const vtxp = vtx.as<Vertex>();
            if (vtxp->hasFlag(flag)) stack.push_back(vtxp);
        }
        while (!stack.empty()) {
            Vertex* const vtxp = stack.back();
            stack.pop_back();
            for (V3GraphEdge& edge : vtxp->inEdges()) {
                Vertex* const fromp = edge.fromp()->as<Vertex>();
                if (fromp->hasFlag(flag)) continue;
                fromp->setFlag(flag);
                stack.push_back(fromp);
            }
        }
    }

    void visitProc(AstNode* logicp, bool noOpt) {
        UASSERT_OBJ(!m_procVtxp, logicp, "Should not nest");
        VL_RESTORER(m_procVtxp);
        m_procVtxp = new ProcVertex{&m_graph, logicp, m_activep};
        if (noOpt) m_procVtxp->setFlag(NOOPT);
        iterateChildrenConst(logicp);
    }

    // VISITORS
    void visit(AstActive* nodep) override {
        VL_RESTORER(m_activep);
        m_activep = nodep;
        iterateAndNextConstNull(nodep->procsp());
    }
    // Always blocks with effects other than writing variables are not optimizable
    void visit(AstAlways* nodep) override {
        visitProc(nodep, nodep->isSuspendable() || nodep->needsVlProcess());
    }
    void visit(AstAlwaysPre* nodep) override { visitProc(nodep, false); }
    void visit(AstAlwaysPost* nodep) override { visitProc(nodep, false); }
    void visit(AstNodeProcedure* nodep) override {
        // Writes by a process running once on init or finish do not matter
        const AstSenTree* const senTreep = m_activep->sentreep();
        if (!nodep->isSuspendable()
            && (senTreep->hasStatic() || senTreep->hasInitial() || senTreep->hasFinal())) {
            iterateChildrenConst(nodep);
            return;
        }
        visitProc(nodep, true);
    }
    void visit(AstFork* nodep) override {
        // Forked processes might run more than once, even if their parent runs once
        if (!m_procVtxp && !m_inFunc) {
            visitProc(nodep, true);
        } else {
            visit(static_cast<AstNode*>(nodep));
        }
    }
    void visit(AstCFunc* nodep) override {
        VL_RESTORER(m_inFunc);
        m_inFunc = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstVarRef* nodep) override {
        VarVertex* const varVtxp = varVertex(nodep->varScopep());
        if (m_procVtxp) {
            if (nodep->access().isWriteOrRW()) new V3GraphEdge{&m_graph, m_procVtxp, varVtxp, 1};
            if (nodep->access().isReadOrRW()) new V3GraphEdge{&m_graph, varVtxp, m_procVtxp, 1};
            if (!varVtxp->isSimpleType()) m_procVtxp->clearCanEvalOnDemand();
        } else if (m_inFunc || nodep->access().isReadOrRW()) {
            // Written by a function, or read outside the graph
            varVtxp->setFlag(NOOPT);
        }
    }
    void visit(AstMemberRef* nodep) override {
        // Accesses through a class or virtual interface handle are not in the graph
        if (m_procVtxp && nodep->access().isWriteOrRW()) m_procVtxp->setFlag(NOOPT);
        nodep->varp()->user2(true);
        iterateChildrenConst(nodep);
    }
    void visit(AstRtmdVar* nodep) override {
        // Mark variables accessible through the RTMD
        if (AstVarRef* const refp = nodep->refp()) varVertex(refp->varScopep())->setFlag(RTMD);
    }
    void visit(AstRand* nodep) override {
        // Draws from the random generator the simulation also uses
        if (m_procVtxp) m_procVtxp->setFlag(NOOPT);  // TODO: should be just covered by isPure.
        iterateChildrenConst(nodep);
    }
    void visit(AstNode* nodep) override {
        // A process with effects other than writing variables affects the simulation
        if (m_procVtxp && (!nodep->isPure() || nodep->isOutputter())) {
            m_procVtxp->setFlag(NOOPT);
        }
        // Reads something other than variables, e.g. $time (as in V3Active)
        if (m_procVtxp && !nodep->isPredictOptimizable()) m_procVtxp->clearCanEvalOnDemand();
        iterateChildrenConst(nodep);
    }

    // CONSTRUCTORS
    explicit RtmdOnDemandVisitor(AstNetlist* netlistp) {
        // Build the graph
        iterateConst(netlistp);
        // Variables accessed through a handle, in any instance, are not optimizable
        for (V3GraphVertex& vtx : m_graph.vertices()) {
            VarVertex* const varVtxp = vtx.cast<VarVertex>();
            if (varVtxp && varVtxp->vscp()->varp()->user2()) varVtxp->setFlag(NOOPT);
        }
        // Propagate the flags
        propagate(NOOPT);
        propagate(RTMD);
        // Number of processes in each loop, by the colors stronglyConnected assigns
        m_graph.stronglyConnected(&V3GraphEdge::followAlwaysTrue);
        std::unordered_map<uint32_t, uint32_t> loopSize;
        for (const V3GraphVertex& vtx : m_graph.vertices()) {
            if (vtx.color() && vtx.is<ProcVertex>()) ++loopSize[vtx.color()];
        }
        // Of the logic only the RTMD depends on, flag what cannot run on demand.
        for (V3GraphVertex& graphVtx : m_graph.vertices()) {
            Vertex& vtx = *graphVtx.as<Vertex>();
            if (vtx.hasFlag(NOOPT)) continue;
            if (!vtx.hasFlag(RTMD)) continue;
            if (ProcVertex* const procVtxp = vtx.cast<ProcVertex>()) {
                // Loops within one process are covered by isCombLogic and isSelfSensitive
                const bool inLoop = vtx.color() && loopSize.at(vtx.color()) > 1;
                if (!procVtxp->activep()->sentreep()->hasCombo() || !isCombLogic(*procVtxp)
                    || inLoop || isSelfSensitive(*procVtxp)) {
                    vtx.setFlag(NCOMB);
                }
            } else if (isMultiDriven(*vtx.as<VarVertex>())) {
                // Multi-driven variables can depend on execution order
                vtx.setFlag(NCOMB);
            }
        }
        propagate(NCOMB);
        if (dumpGraphLevel() >= 6) m_graph.dumpDotFilePrefixed("rtmd_ondemand");

        VDouble0 statRtmdOnlySeq;
        VDouble0 statRtmdOnlyComb;
        for (V3GraphVertex& vtx : m_graph.vertices()) {
            ProcVertex* const logicVtxp = vtx.cast<ProcVertex>();
            if (!logicVtxp) continue;
            if (logicVtxp->hasFlag(NOOPT)) continue;
            if (!logicVtxp->hasFlag(RTMD)) continue;
            // This logic computes (transitively) values only read through the RTMD
            AstNodeProcedure* const procp = logicVtxp->procp();
            UASSERT_OBJ(procp->stmtsp(), procp, "No statements, but writes an RTMD variable");
            // Sequential RTMD logic stays scheduled with the rest of the logic,
            // keeping its state up to date, but only runs when told at runtime.
            if (logicVtxp->hasFlag(NCOMB)) {
                ++statRtmdOnlySeq;
                FileLine* const flp = procp->fileline();
                AstCExpr* const condp = new AstCExpr{
                    flp, AstCExpr::Pure{}, "vlSymsp->_vm_contextp__->calcUnusedSigs()", 1};
                procp->addStmtsp(new AstIf{flp, condp, procp->stmtsp()->unlinkFrBackWithNext()});
                continue;
            }
            // Pure combinational logic (outputs are fully defined by inputs),
            // can be evaluated on demand
            ++statRtmdOnlyComb;
            // Scheduled separately
            procp->setRtmdOnlyComb();
        }

        V3Stats::addStat("Optimizations, RTMD only seq", statRtmdOnlySeq);
        V3Stats::addStat("Optimizations, RTMD only comb", statRtmdOnlyComb);
    }

public:
    static void apply(AstNetlist* netlistp) { RtmdOnDemandVisitor{netlistp}; }
};

void V3Rtmd::onDemandAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    RtmdOnDemandVisitor::apply(nodep);
    V3Global::dumpCheckGlobalTree("rtmdondemand", 0, dumpTreeEitherLevel() >= 3);
}
