// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Dataflow based optimization of combinational logic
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
// High level entry points from Ast world to the DFG optimizer.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3DfgOptimizer.h"

#include "V3Dfg.h"
#include "V3DfgPasses.h"
#include "V3Error.h"

#include <unordered_set>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

class DataflowOptimize final {
    // NODE STATE
    // AstVar::user1 -> int, used as a bit-field
    // - bit0: Read via AstMemberRef (virtual interface)
    // - bit1: Written via AstMemberRef (virtual interface)
    // AstVarScope::user1 -> int, used as a bit-field
    // - bit0: Read outside the containing module/netlist
    // - bit1: Written via AstVarXRef (hierarchical reference)
    // - bit2: Read by logic in same module/netlist not represented in DFG
    // - bit3: Written by logic in same module/netlist not represented in DFG
    // - bit4: Has READWRITE references
    // - bit5: Has DfgPrev instance
    // - bit31-6: Reference count, how many DfgVertexVar represent this variable
    //
    // AstNode::user2/user3/user4 can be used by various DFG algorithms
    const VNUser1InUse m_user1InUse;

    // STATE
    V3DfgContext m_ctx;  // The context holding values that need to persist across multiple graphs

    void endOfStage(const std::string& name) {
        if (VL_UNLIKELY(v3Global.opt.stats())) V3Stats::statsStage("dfg-" + name);
    }

    void endOfStage(const std::string& name, const DfgGraph& dfg,
                    const std::vector<std::unique_ptr<DfgGraph>>& componentps) {
        // Dump the graphs for debugging
        if (VL_UNLIKELY(dumpDfgLevel() >= 5)) {
            if (dfg.size() > 0) dfg.dumpDotFilePrefixed(name);
            for (const std::unique_ptr<DfgGraph>& componentp : componentps) {
                if (componentp->size() > 0) componentp->dumpDotFilePrefixed(name);
            }
        }
        // Type check the graphs
        if (VL_UNLIKELY(v3Global.opt.debugCheck())) {
            V3DfgPasses::typeCheck(dfg);
            for (const std::unique_ptr<DfgGraph>& componentp : componentps) {
                V3DfgPasses::typeCheck(*componentp);
            }
        }
        // Dump stage stats
        endOfStage(name);
    }

    // Mark variables with external references
    void markExternallyReferencedVariables(AstNetlist* netlistp) {
        std::vector<AstVarScope*> ifaceVscps;  // Variables in interfaces
        netlistp->foreach([&](AstNode* nodep) {
            // Check variable flags
            if (AstVarScope* const vscp = VN_CAST(nodep, VarScope)) {
                const AstVar* const varp = vscp->varp();
                // Force has already been processed
                const bool hasExtRd =  //
                    varp->isPrimaryIO()  // Top level port - readable
                    || varp->isSigUserRdPublic()  // Readable by user
                    || varp->constPoolEntry()  // Held in V3ConstPool lookup cache, keep
                    ;
                const bool hasExtWr =  //
                    (varp->isPrimaryIO() && varp->isNonOutput())  // Top level port - writable
                    || varp->isSigUserRWPublic()  // Writable by user
                    || varp->keepPort()  // Kept port of a non-inlined module
                    ;
                if (hasExtRd) DfgVertexVar::setHasExtRdRefs(vscp);
                if (hasExtWr) DfgVertexVar::setHasExtWrRefs(vscp);
                if (VN_IS(vscp->scopep()->modp(), Iface)) ifaceVscps.push_back(vscp);
                return;
            }
            // Check member references. The referenced instance is not known statically.
            if (const AstMemberRef* const refp = VN_CAST(nodep, MemberRef)) {
                AstVar* const varp = refp->varp();
                if (refp->access().isReadOrRW()) varp->user1(varp->user1() | 0x01);
                if (refp->access().isWriteOrRW()) varp->user1(varp->user1() | 0x02);
                return;
            }
            // Variables read by descriptors are read externally
            if (const AstRtmdVar* const sigp = VN_CAST(nodep, RtmdVar)) {
                if (sigp->refp()) DfgVertexVar::setHasExtRdRefs(sigp->vscp());
                return;
            }
            // Check references
            if (const AstVarRef* const refp = VN_CAST(nodep, VarRef)) {
                if (refp->access().isRW()) DfgVertexVar::setHasRWRefs(refp->varScopep());
                UASSERT_OBJ(!refp->classOrPackagep(), refp, "V3Scope should have removed");
                return;
            }
            UASSERT_OBJ(!VN_IS(nodep, VarXRef), nodep, "V3Scope should have removed");
            // Check cell ports
            if (const AstCell* const cellp = VN_CAST(nodep, Cell)) {
                // Why does this not hold?
                UASSERT_OBJ(true || !cellp->pinsp(), cellp, "Pins should have been lowered");
                return;
            }
        });
        // Mark all instances of variables read through a member reference.
        // Written vars are rejected by V3Dfg::isSupported.
        for (AstVarScope* const vscp : ifaceVscps) {
            if (vscp->varp()->user1() & 0x01) DfgVertexVar::setHasExtRdRefs(vscp);
        }
    }

    void preserveFeedbackReads(DfgGraph& dfg) {
        std::unordered_set<AstAlways*> alwaysps;
        for (DfgVertexAst& vtx : dfg.astVertices()) {
            if (const DfgAstRd* const rd = vtx.cast<DfgAstRd>()) {
                if (AstAlways* const alwaysp = rd->sensitiveAlwaysp()) alwaysps.insert(alwaysp);
            }
        }
        if (alwaysps.empty()) return;

        std::unordered_set<AstVarScope*> writtenVscps;
        for (AstAlways* const alwaysp : alwaysps) {
            alwaysp->foreach([&](const AstVarRef* refp) {
                if (!refp->access().isReadOnly()) writtenVscps.insert(refp->varScopep());
            });
        }
        std::vector<DfgVertex*> pending;
        for (DfgVertexVar& varp : dfg.varVertices()) {
            if (writtenVscps.count(varp.vscp())) pending.emplace_back(&varp);
        }
        std::unordered_set<DfgVertex*> visited;
        while (!pending.empty()) {
            DfgVertex* const vtxp = pending.back();
            pending.pop_back();
            if (!visited.insert(vtxp).second) continue;
            if (DfgAstRd* const rd = vtxp->cast<DfgAstRd>()) {
                if (AstAlways* const alwaysp = rd->sensitiveAlwaysp()) {
                    const AstVarRef* const refp = VN_CAST(rd->exprp(), VarRef);
                    UASSERT_OBJ(refp, rd, "Expected AstVarRef for sensitive DfgAstRd");
                    DfgVertexVar::setHasModRdRefs(refp->varScopep());
                    VL_DO_DANGLING(rd->unlinkDelete(dfg), rd);
                }
                continue;
            }
            vtxp->foreachSink([&](DfgVertex& sink) {
                pending.emplace_back(&sink);
                return false;
            });
        }
    }

    void optimize(DfgGraph& dfg) {
        // Remove unobservable variabels and logic that drives only such variables
        V3DfgPasses::removeUnobservable(dfg, m_ctx);
        endOfStage("removeUnobservable", dfg, {});

        // Synthesize DfgLogic vertices
        V3DfgPasses::synthesize(dfg, m_ctx);
        preserveFeedbackReads(dfg);
        endOfStage("synthesize", dfg, {});

        // Extract the cyclic sub-graphs, so breakCycles can operate on small graphs,
        // make all of them acyclic, then merge them back to the main graph
        {
            std::vector<std::unique_ptr<DfgGraph>> comps = dfg.extractCyclicComponents("cyclic");
            for (const auto& cp : comps) V3DfgPasses::breakCycles(*cp, m_ctx);
            dfg.mergeGraphs(std::move(comps));
            endOfStage("breakCycles", dfg, {});
        }

        // Split the now entirely acyclic DFG into [weakly] connected components
        std::vector<std::unique_ptr<DfgGraph>> comps = dfg.splitIntoComponents("acyclic");
        UASSERT(dfg.size() == 0, "DfgGraph should have become empty");
        endOfStage("splitAcyclic", dfg, comps);

        // Main pass pipeline - optimize each acyclic component
        {
            for (auto& cp : comps) V3DfgPasses::removeSelects(*cp, m_ctx.m_removeSelectsContext);
            endOfStage("removeSelects", dfg, comps);
            for (const auto& cp : comps) V3DfgPasses::inlineVars(*cp);
            endOfStage("inlineVars", dfg, comps);
            for (auto& cp : comps) V3DfgPasses::cse(*cp, m_ctx.m_cseContext0);
            endOfStage("cse0", dfg, comps);
            for (auto& cp : comps) V3DfgPasses::binToOneHot(*cp, m_ctx.m_binToOneHotContext);
            endOfStage("binToOneHot", dfg, comps);
            for (auto& cp : comps) V3DfgPasses::peephole(*cp, m_ctx.m_peepholeContext);
            endOfStage("peephole", dfg, comps);

            // Accumulate patterns for reporting
            if (v3Global.opt.dumpDfgPatterns()) V3DfgPasses::dumpPatterns(comps);

            for (auto& cp : comps) V3DfgPasses::pushDownSels(*cp, m_ctx.m_pushDownSelsContext);
            endOfStage("pushDownSels", dfg, comps);
            for (auto& cp : comps) V3DfgPasses::cse(*cp, m_ctx.m_cseContext1);
            endOfStage("cse1", dfg, comps);
        }

        // Merge everything back under the main graph
        dfg.mergeGraphs(std::move(comps));
        endOfStage("optimized", dfg, {});

        // Regularize the graph after merging it all back together so all
        // references are known and we only need to iterate the Ast once
        // to replace redundant variables.
        V3DfgPasses::regularize(dfg, m_ctx.m_regularizeContext);
        endOfStage("regularize", dfg, {});
    }

    explicit DataflowOptimize(AstNetlist* netlistp) {
        // Mark variables with external references
        markExternallyReferencedVariables(netlistp);
        // Dump stage stats
        endOfStage("init");
        // Post V3Scope application. Run on whole netlist.
        UINFO(4, "Applying DFG optimization to entire netlist");
        // Build the DFG of the entire netlist
        const std::unique_ptr<DfgGraph> dfgp = V3DfgPasses::astToDfg(*netlistp, m_ctx);
        endOfStage("astToDfg", *dfgp, {});
        // Actually process the graph
        optimize(*dfgp);
        // Convert back to Ast
        V3DfgPasses::dfgToAst(*dfgp, m_ctx);
        endOfStage("dfgToAst", *dfgp, {});
        // Reset interned types so the corresponding Ast types can be garbage collected
        DfgDataType::reset();
        // Dump stage stats
        endOfStage("fini");
    }

public:
    static void apply(AstNetlist* netlistp) { DataflowOptimize{netlistp}; }
};

void V3DfgOptimizer::optimize(AstNetlist* netlistp) {
    UINFO(2, __FUNCTION__ << ":");
    DataflowOptimize::apply(netlistp);
    V3Global::dumpCheckGlobalTree("dfg-optimize", 0, dumpTreeEitherLevel() >= 3);
}
