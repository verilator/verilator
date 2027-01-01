// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Implementations of simple passes over DfgGraph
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

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3DfgPasses.h"

#include "V3Ast.h"
#include "V3Dfg.h"
#include "V3File.h"
#include "V3Global.h"
#include "V3String.h"

VL_DEFINE_DEBUG_FUNCTIONS;

void V3DfgPasses::removeUnobservable(DfgGraph& dfg, V3DfgContext& dfgCtx) {
    V3DfgRemoveUnobservableContext& ctx = dfgCtx.m_removeUnobservableContext;

    // Enqueue all DfgLogic vertices to work list
    DfgWorklist workList{dfg};
    for (DfgVertex& vtx : dfg.opVertices()) {
        if (vtx.is<DfgLogic>()) workList.push_front(vtx);
    }

    // Remove all logic that only drives unobservable variables
    workList.foreach([&](DfgVertex& vtx) {
        DfgLogic* const logicp = vtx.as<DfgLogic>();
        // Check all variables driven by this logic are removable
        const bool used = logicp->foreachSink([&](DfgVertex& snk) {
            DfgUnresolved* const uVtxp = snk.as<DfgUnresolved>();
            DfgVertexVar* const vVtxp = uVtxp->firtsSinkp()->as<DfgVertexVar>();
            if (vVtxp->hasSinks()) return true;
            if (vVtxp->isObserved()) return true;
            return false;
        });
        // If some are used, the logic must stay in the Ast
        if (used) return;
        // If impure, it must stay in the Ast
        if (!logicp->isPure()) return;
        // Enqueue logic driving the inputs of this logic we are about to delete
        logicp->foreachSource([&](DfgVertex& src) {
            DfgVertexVar* const varp = src.as<DfgVertexVar>();
            if (!varp->srcp()) return false;
            varp->srcp()->as<DfgUnresolved>()->foreachSource([&](DfgVertex& driver) {
                workList.push_front(*driver.as<DfgLogic>());
                return false;
            });
            return false;
        });
        // Delete this logic both from the Dfg and the Ast
        AstNode* const nodep = logicp->nodep();
        VL_DO_DANGLING(logicp->unlinkDelete(dfg), logicp);
        VL_DO_DANGLING(nodep->unlinkFrBack()->deleteTree(), nodep);
        ++ctx.m_logicDeleted;
    });

    // Remove unobservable variables
    for (DfgVertexVar* const vVtxp : dfg.varVertices().unlinkable()) {
        if (vVtxp->hasSinks()) continue;
        if (vVtxp->isObserved()) continue;
        DfgVertex* const srcp = vVtxp->srcp();  // Must be a DfgUnresolved or nullptr
        VL_DO_DANGLING(vVtxp->unlinkDelete(dfg), vVtxp);
        if (srcp) {
            srcp->foreachSource([&](DfgVertex& src) {
                src.as<DfgLogic>()->setDrivesUnusedVars();
                return false;
            });
            VL_DO_DANGLING(srcp->unlinkDelete(dfg), srcp);
        }
        ++ctx.m_varsRemoved;
    }

    // Finally remove logic from the Dfg if it drives no variables in the graph.
    // These should only be those with side effects.
    for (DfgVertex* const vtxp : dfg.opVertices().unlinkable()) {
        DfgLogic* const logicp = vtxp->cast<DfgLogic>();
        if (!logicp) continue;
        if (logicp->hasSinks()) continue;
        // Input variables will be read in Ast code, add Ast reference vertices
        // AstVar/AstVarScope::user2p() -> corresponding DfgVertexVar* in the graph
        const VNUser2InUse m_user2InUse;
        logicp->foreachSource([](DfgVertex& src) {
            src.as<DfgVertexVar>()->vscp()->user2p(&src);
            return false;
        });
        V3DfgPasses::addAstRefs(dfg, logicp->nodep(), logicp->scopep(), [](AstNode* varp) {  //
            return varp->user2u().to<DfgVertexVar*>();
        });
        VL_DO_DANGLING(logicp->unlinkDelete(dfg), logicp);
        ++ctx.m_logicRemoved;
    }
}

void V3DfgPasses::removeSelects(DfgGraph& dfg, V3DfgRemoveSelectsContext& ctx) {

    std::vector<DfgSel*> selps;
    for (DfgVertex& vtx : dfg.opVertices()) {
        DfgSel* const selp = vtx.cast<DfgSel>();
        if (!selp) continue;
        selps.push_back(selp);
    }

    for (DfgSel* const selp : selps) {
        FileLine* const flp = selp->fileline();
        const DfgDataType& dtype = selp->dtype();

        // Remove full width selects
        if (selp->fromp()->dtype() == dtype) {
            ++ctx.m_removedFullWidth;
            selp->replaceWith(selp->fromp());
            VL_DO_DANGLING(selp->unlinkDelete(dfg), selp);
            continue;
        }

        // Push selects through synthesis temporaries only
        DfgVarPacked* const varp = selp->fromp()->cast<DfgVarPacked>();
        if (!varp || !varp->tmpForp()) continue;

        // Find the driver of this range
        const auto pair = varp->driverOfRange(selp->lsb(), selp->width());
        DfgVertex* const driverp = pair.first;
        const uint32_t driverLsb = pair.second;
        if (!driverp) continue;

        // If partial driver is the whole thing we are looking for, just replace with that
        if (driverp->dtype() == dtype) {
            ++ctx.m_replacedWithWholeDriver;
            selp->replaceWith(driverp);
            VL_DO_DANGLING(selp->unlinkDelete(dfg), selp);
            continue;
        }

        // Otherwise create a new select from the partial driver
        ++ctx.m_replacedWithSelFromDriver;
        DfgSel* const newSelp = new DfgSel{dfg, flp, dtype};
        newSelp->lsb(driverLsb);
        newSelp->fromp(driverp);
        selp->replaceWith(newSelp);
        VL_DO_DANGLING(selp->unlinkDelete(dfg), selp);
    }
}

void V3DfgPasses::inlineVars(DfgGraph& dfg) {
    for (DfgVertexVar& vtx : dfg.varVertices()) {
        // Nothing to inline it into
        if (!vtx.hasSinks()) continue;
        // Nohting to inline
        DfgVertex* const srcp = vtx.srcp();
        if (!srcp) continue;
        // Value can differ from driver
        if (vtx.isVolatile()) continue;
        // Keep a variable read in another scope, it would only be replaced with a temporary
        if (!DfgFence::mayMove(*srcp) && DfgFence::isReadInOtherScope(vtx)) continue;
        // Partial driver cannot be inlined
        if (srcp->is<DfgVertexSplice>()) continue;
        if (srcp->is<DfgUnitArray>()) continue;
        // Don't inline CReset
        if (srcp->is<DfgCReset>()) continue;
        // Okie dokie, here we go ...
        vtx.replaceWith(srcp);
    }
}

// Implements V3DfgPasses::copyRtmdOnly
class CopyRtmdOnly final {
    // STATE
    const DfgGraph& m_dfg;  // The graph to copy from
    DfgGraph& m_rtmdDfg;  // The graph to copy into
    // The vertex in 'm_rtmdDfg' standing for a vertex of 'm_dfg'
    DfgUserMap<DfgVertex*> m_copyps = m_dfg.makeUserMap<DfgVertex*>();

    // METHODS

    // The value of 'vtx' is held in a variable however 'm_dfg' is optimized,
    // so the copy can read that variable instead of computing the value.
    static bool isAvailable(const DfgVertex& vtx) {
        // The variable of a DfgPrev is kept, as it has a DfgPrev
        if (vtx.is<DfgPrev>()) return true;
        const DfgVertexVar* const varp = vtx.cast<DfgVertexVar>();
        if (!varp) return false;
        // Not computed in 'm_dfg'
        if (!varp->srcp()) return true;
        // Kept, as it has a DfgPrev
        if (varp->hasPrev()) return true;
        // Kept if read externally, other than by descriptors
        return varp->hasExtRdRefs() && !varp->hasOnlyRtmdExtRdRefs();
    }

    // New vertex in 'm_rtmdDfg' for variable 'vscp'
    DfgVertexVar* newVar(AstVarScope* vscp, const DfgDataType& dtype) {
        if (dtype.isArray()) return new DfgVarArray{m_rtmdDfg, vscp};
        return new DfgVarPacked{m_rtmdDfg, vscp};
    }

    // New vertex in 'm_rtmdDfg' standing for 'vtx'
    DfgVertex* newVtx(const DfgVertex& vtx) {
        if (const DfgPrev* const prevp = vtx.cast<DfgPrev>()) {
            return newVar(prevp->vscp(), prevp->dtype());
        }

        if (const DfgVertexVar* const varp = vtx.cast<DfgVertexVar>()) {
            DfgVertexVar* const newp = newVar(varp->vscp(), varp->dtype());
            newp->driverFileLine(varp->driverFileLine());
            newp->driverScopep(varp->driverScopep());
            newp->tmpForp(varp->tmpForp());
            return newp;
        }

        FileLine* const flp = vtx.fileline();
        switch (vtx.type()) {
        case VDfgType::Const: return new DfgConst{m_rtmdDfg, flp, vtx.as<DfgConst>()->num()};
        case VDfgType::Sel: {
            DfgSel* const selp = new DfgSel{m_rtmdDfg, flp, vtx.dtype()};
            selp->lsb(vtx.as<DfgSel>()->lsb());
            return selp;
        }

        // LCOV_EXCL_START
        case VDfgType::Add: return new DfgAdd{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::And: return new DfgAnd{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::ArraySel: return new DfgArraySel{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Fence: {
            AstScope* const scopep = vtx.as<DfgFence>()->scopep();
            return new DfgFence{m_rtmdDfg, flp, vtx.dtype(), scopep};
        }
        case VDfgType::Concat: return new DfgConcat{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Cond: return new DfgCond{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::CountOnes: return new DfgCountOnes{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::CReset: return new DfgCReset{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Div: return new DfgDiv{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::DivS: return new DfgDivS{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Eq: return new DfgEq{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::EqCase: return new DfgEqCase{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::EqWild: return new DfgEqWild{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Extend: return new DfgExtend{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::ExtendS: return new DfgExtendS{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Gt: return new DfgGt{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Gte: return new DfgGte{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::GteS: return new DfgGteS{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::GtS: return new DfgGtS{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::LogAnd: return new DfgLogAnd{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::LogEq: return new DfgLogEq{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::LogIf: return new DfgLogIf{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::LogNot: return new DfgLogNot{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::LogOr: return new DfgLogOr{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Lt: return new DfgLt{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Lte: return new DfgLte{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::LteS: return new DfgLteS{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::LtS: return new DfgLtS{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::MatchMasked: return new DfgMatchMasked{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::ModDiv: return new DfgModDiv{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::ModDivS: return new DfgModDivS{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Mul: return new DfgMul{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::MulS: return new DfgMulS{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Mux: return new DfgMux{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Negate: return new DfgNegate{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Neq: return new DfgNeq{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::NeqCase: return new DfgNeqCase{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::NeqWild: return new DfgNeqWild{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Not: return new DfgNot{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::OneHot: return new DfgOneHot{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::OneHot0: return new DfgOneHot0{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Or: return new DfgOr{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Pow: return new DfgPow{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::PowSS: return new DfgPowSS{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::PowSU: return new DfgPowSU{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::PowUS: return new DfgPowUS{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::RedAnd: return new DfgRedAnd{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::RedOr: return new DfgRedOr{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::RedXor: return new DfgRedXor{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Rep: return new DfgRep{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::ShiftL: return new DfgShiftL{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::ShiftR: return new DfgShiftR{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::ShiftRS: return new DfgShiftRS{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::SpliceArray: return new DfgSpliceArray{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::SplicePacked: return new DfgSplicePacked{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::StreamL: return new DfgStreamL{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::StreamR: return new DfgStreamR{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Sub: return new DfgSub{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::UnitArray: return new DfgUnitArray{m_rtmdDfg, flp, vtx.dtype()};
        case VDfgType::Xor: return new DfgXor{m_rtmdDfg, flp, vtx.dtype()};

        case VDfgType::AstRd:
        case VDfgType::Logic:
        case VDfgType::Prev:
        case VDfgType::Unresolved:
        case VDfgType::VarArray:
        case VDfgType::VarPacked: vtx.v3fatalSrc("Not an operation vertex");
        }
        VL_UNREACHABLE;
        // LCOV_EXCL_STOP
    }

    CopyRtmdOnly(const DfgGraph& dfg, DfgGraph& rtmdDfg, V3DfgRtmdSeparateContext& ctx)
        : m_dfg{dfg}
        , m_rtmdDfg{rtmdDfg} {
        // Copy the variables only read externally via the RTMD, and the logic computing them
        std::vector<const DfgVertex*> stack;
        for (const DfgVertexVar& vtx : m_dfg.varVertices()) {
            if (!vtx.hasOnlyRtmdExtRdRefs()) continue;
            if (isAvailable(vtx)) continue;
            ++ctx.m_varsCopied;
            stack.push_back(&vtx);
        }
        std::vector<const DfgVertex*> computedps;  // Vertices whose copy computes the value
        while (!stack.empty()) {
            const DfgVertex& vtx = *stack.back();
            stack.pop_back();
            DfgVertex*& copypr = m_copyps[vtx];
            if (copypr) continue;
            copypr = newVtx(vtx);
            if (isAvailable(vtx)) continue;
            computedps.push_back(&vtx);
            vtx.foreachSource([&](const DfgVertex& src) {
                stack.push_back(&src);
                return false;
            });
        }
        // Connect the copies computing their value to the copies of their inputs
        for (const DfgVertex* const vtxp : computedps) {
            DfgVertex* const copyp = m_copyps.at(*vtxp);
            if (const DfgVertexSplice* const splicep = vtxp->cast<DfgVertexSplice>()) {
                splicep->foreachDriver([&](const DfgVertex& src, uint32_t lo, FileLine* flp) {
                    copyp->as<DfgVertexSplice>()->addDriver(m_copyps.at(src), lo, flp);
                    return false;
                });
                continue;
            }
            for (size_t i = 0; i < vtxp->nInputs(); ++i) {
                if (const DfgVertex* const srcp = vtxp->inputp(i)) {
                    copyp->inputp(i, m_copyps.at(*srcp));
                }
            }
        }
    }

public:
    static std::unique_ptr<DfgGraph> apply(const DfgGraph& dfg, V3DfgRtmdSeparateContext& ctx) {
        std::unique_ptr<DfgGraph> rtmdDfgp{new DfgGraph{dfg.ctx(), dfg.name() + "-rtmdOnly"}};
        CopyRtmdOnly{dfg, *rtmdDfgp, ctx};
        return rtmdDfgp;
    }
};

std::unique_ptr<DfgGraph> V3DfgPasses::copyRtmdOnly(const DfgGraph& dfg,
                                                    V3DfgRtmdSeparateContext& ctx) {
    return CopyRtmdOnly::apply(dfg, ctx);
}

void V3DfgPasses::removeUnused(DfgGraph& dfg) {
    // Worklist based algoritm
    DfgWorklist workList{dfg};

    // Add all unused operation vertices to the work list
    for (DfgVertex& vtx : dfg.opVertices()) {
        if (vtx.hasSinks()) continue;
        // This vertex is unused. Add to work list.
        workList.push_front(vtx);
    }

    // Also add all unused temporaries created during synthesis
    for (DfgVertexVar& vtx : dfg.varVertices()) {
        if (!vtx.tmpForp()) continue;
        if (vtx.hasSinks()) continue;
        if (vtx.hasDfgRefs()) continue;
        // This vertex is unused. Add to work list.
        workList.push_front(vtx);
    }

    // Process the work list
    workList.foreach([&](DfgVertex& vtx) {
        // DfgLogic should have been synthesized or removed
        UASSERT_OBJ(!vtx.is<DfgLogic>(), &vtx, "Should not be DfgLogic");
        // If used, then nothing to do, so move on
        if (vtx.hasSinks()) return;
        // If temporary used in another graph, we need to keep it
        if (const DfgVertexVar* const varp = vtx.cast<DfgVertexVar>()) {
            UASSERT_OBJ(varp->tmpForp(), varp, "Non-temporary variable should not be visited");
            if (varp->hasDfgRefs()) return;
        }
        // Add sources of unused vertex to work list
        vtx.foreachSource([&](DfgVertex& src) {
            // We only remove actual operation vertices and synthesis temporaries in this loop
            if (src.is<DfgConst>()) return false;
            const DfgVertexVar* const varp = src.cast<DfgVertexVar>();
            if (varp && !varp->tmpForp()) return false;
            // Add source to workList
            workList.push_front(src);
            return false;
        });
        // Remove the unused vertex
        vtx.unlinkDelete(dfg);
    });

    // Remove unused and undriven variable vertices
    for (DfgVertexVar* const vtxp : dfg.varVertices().unlinkable()) {
        if (!vtxp->hasSinks() && !vtxp->srcp()) VL_DO_DANGLING(vtxp->unlinkDelete(dfg), vtxp);
    }

    // Finally remove unused constants
    for (DfgConst* const vtxp : dfg.constVertices().unlinkable()) {
        if (!vtxp->hasSinks()) VL_DO_DANGLING(vtxp->unlinkDelete(dfg), vtxp);
    }
}

void V3DfgPasses::binToOneHot(DfgGraph& dfg, V3DfgBinToOneHotContext& ctx) {
    // Structure to keep track of comparison details
    struct Term final {
        DfgVertex* m_vtxp = nullptr;  // Vertex to replace
        bool m_inv = false;  // '!=', instead of '=='
        Term() = default;
        Term(DfgVertex* vtxp, bool inv)
            : m_vtxp{vtxp}
            , m_inv{inv} {}
    };

    // List of vertices that are used as sources
    std::vector<DfgVertex*> srcps;

    // Map from 'vertices' -> 'value beign compared' -> 'terms'
    using Val2Terms = std::map<uint32_t, std::vector<Term>>;
    DfgUserMap<Val2Terms> vtx2Val2Terms = dfg.makeUserMap<Val2Terms>();

    // Only consider input variables from a reasonable range:
    // - not too big to avoid huge tables, you are doomed anyway at that point..
    // - not too small, as it's probably not worth it
    constexpr uint32_t WIDTH_MIN = 7;
    constexpr uint32_t WIDTH_MAX = 20;
    const auto widthOk = [](const DfgVertex* vtxp) {
        const uint32_t width = vtxp->width();
        return WIDTH_MIN <= width && width <= WIDTH_MAX;
    };

    // Do not convert terms that look like they are in a Cond tree
    // the C++ compiler can generate jump tables for these
    const std::function<bool(const DfgVertex*, bool)> useOk
        = [&](const DfgVertex* vtxp, bool inv) -> bool {
        // Go past a single 'Not' sink, which is common
        if (DfgVertex* const sinkp = vtxp->singleSink()) {
            if (sinkp->is<DfgNot>()) return useOk(sinkp, !inv);
        }
        const bool condTree = vtxp->foreachSink([&](const DfgVertex& sink) {
            const DfgCond* const condp = sink.cast<DfgCond>();
            if (!condp) return false;
            if (condp->condp() != vtxp) return false;
            return inv ? condp->thenp()->is<DfgCond>() : condp->elsep()->is<DfgCond>();
        });
        return !condTree;
    };

    // Look at all comparison nodes and build the 'Val2Terms' map for each source vertex
    uint32_t nTerms = 0;
    for (DfgVertex& vtx : dfg.opVertices()) {
        DfgVertex* srcp = nullptr;
        uint32_t val = 0;
        bool inv = false;
        if (DfgEq* const eqp = vtx.cast<DfgEq>()) {
            DfgConst* const constp = eqp->lhsp()->cast<DfgConst>();
            if (!constp || !widthOk(constp) || !useOk(eqp, false)) continue;
            srcp = eqp->rhsp();
            val = constp->toU32();
            inv = false;
        } else if (DfgNeq* const neqp = vtx.cast<DfgNeq>()) {
            DfgConst* const constp = neqp->lhsp()->cast<DfgConst>();
            if (!constp || !widthOk(constp) || !useOk(neqp, true)) continue;
            srcp = neqp->rhsp();
            val = constp->toU32();
            inv = true;
        } else if (DfgRedAnd* const redAndp = vtx.cast<DfgRedAnd>()) {
            srcp = redAndp->srcp();
            if (!widthOk(srcp) || !useOk(redAndp, false)) continue;
            val = (1U << srcp->width()) - 1;
            inv = false;
        } else if (DfgRedOr* const redOrp = vtx.cast<DfgRedOr>()) {
            srcp = redOrp->srcp();
            if (!widthOk(srcp) || !useOk(redOrp, true)) continue;
            val = 0;
            inv = true;
        } else if (DfgSel* const selp = vtx.cast<DfgSel>()) {
            // Special case: Sel(ShiftL(1, src),lsb,width=1)
            if (selp->width() != 1) continue;
            DfgShiftL* const shiftLp = selp->fromp()->cast<DfgShiftL>();
            if (!shiftLp) continue;
            const DfgConst* const constp = shiftLp->lhsp()->cast<DfgConst>();
            if (!constp || !useOk(selp, false)) continue;
            if (!constp->hasValue(1)) continue;
            srcp = shiftLp->rhsp();
            if (!widthOk(srcp)) continue;
            val = selp->lsb();
            inv = false;
        } else {
            // Not a comparison-like vertex
            continue;
        }
        // Grab Val2Terms for this vertex
        Val2Terms& val2Terms = vtx2Val2Terms[srcp];
        // Remeber and on first encounter
        if (val2Terms.empty()) srcps.emplace_back(srcp);
        // Record term
        val2Terms[val].emplace_back(&vtx, inv);
        ++nTerms;
    }

    // Somewhat arbitrarily, only apply if more than 64 unique comparisons are required
    constexpr uint32_t TERM_LIMIT = 65;
    // This should hold, otherwise we do redundant work gathering terms that will never be used
    static_assert((1U << WIDTH_MIN) >= TERM_LIMIT, "TERM_LIMIT too big relative to 2**WIDTH_MIN");

    // Fast path exit if we surely don't need to convet anything
    if (nTerms < TERM_LIMIT) return;

    DfgVertex::ScopeCache scopeCache;

    // Create decoders for each srcp
    for (DfgVertex* const srcp : srcps) {
        const Val2Terms& val2Terms = vtx2Val2Terms[srcp];

        // If not enough terms in this vertex, ignore
        if (val2Terms.size() < TERM_LIMIT) continue;

        // Width of the decoded binary value
        const uint32_t width = srcp->width();
        // Number of bits in the input operand
        const uint32_t nBits = 1U << width;

        // Construct the decoder by converting many "const == vtx" by:
        // - Adding a single decoder block, where 'tab' is zero initialized:
        //     always_comb begin
        //        tab[pre] = 0;
        //        tab[vtx] = 1;
        //        pre = vtx;
        //     end
        //   We mark 'pre' so the write is ignored during scheduling, so this
        //   won't cause a combinational cycle.
        //   Note that albeit this looks like partial udpates to 'tab', the
        //   actual result is that only one value in 'tab' is ever one, while
        //   all the others are always zero.
        // - and replace the comparisons with 'tab[const]'

        FileLine* const flp = srcp->fileline();
        AstScope* const scopep = srcp->scopep(scopeCache, true);

        AstActive* const staticActivep = [scopep]() {
            // Try to find the existing static AstActive
            for (AstNode* const nodep : scopep->blockspList()) {
                AstActive* const activep = VN_CAST(nodep, Active);
                if (!activep) continue;
                if (activep->sentreep()->hasStatic()) return activep;
            }
            // If there isn't one, create a new one
            FileLine* const flp = scopep->fileline();
            AstSenTree* const stp = new AstSenTree{flp, new AstSenItem{flp, AstSenItem::Static{}}};
            AstActive* const activep = new AstActive{flp, "", stp};
            activep->senTreeStorep(stp);
            scopep->addBlocksp(activep);
            return activep;
        }();
        AstActive* const combActivep = scopep->comboActivep(true);

        // Required data types
        const DfgDataType& idxDType = srcp->dtype();
        const DfgDataType& bitDType = DfgDataType::packed(1);
        const DfgDataType& tabDType = DfgDataType::array(bitDType, nBits);

        // The index variable
        DfgVarPacked* idxVtxp = [&]() {
            // If there is an existing result variable, use that
            if (DfgVertexVar* const vp = srcp->getResultVar()) return vp->as<DfgVarPacked>();
            // Otherwise create a new variable
            DfgVertexVar* const vtxp = dfg.makeNewVar(flp, "BinToOneHot_Idx", idxDType, scopep);
            vtxp->vscp()->varp()->isInternal(true);
            vtxp->srcp(srcp);
            return vtxp->as<DfgVarPacked>();
        }();
        AstVarScope* const idxVscp = idxVtxp->vscp();
        // The previous index variable - we don't need a vertex for this
        AstVarScope* const preVscp = [&]() {
            DfgVertexVar* const vtxp = dfg.makeNewVar(flp, "BinToOneHot_Pre", idxDType, scopep);
            AstVarScope* const vscp = vtxp->vscp();
            VL_DO_DANGLING(vtxp->unlinkDelete(dfg), vtxp);
            vscp->varp()->isInternal(true);
            vscp->varp()->noReset(true);
            vscp->varp()->setIgnoreSchedWrite();
            return vscp;
        }();
        // The table variable
        DfgVarArray* const tabVtxp = [&]() {
            DfgVertexVar* const varp = dfg.makeNewVar(flp, "BinToOneHot_Tab", tabDType, scopep);
            varp->vscp()->varp()->isInternal(true);
            varp->vscp()->varp()->noReset(true);
            varp->setHasModWrRefs();
            return varp->as<DfgVarArray>();
        }();

        ++ctx.m_decodersCreated;

        // Initialize 'tab' and 'pre' variables statically
        AstInitialStatic* const initp = new AstInitialStatic{flp, nullptr};
        staticActivep->addProcsp(initp);
        {  // pre = 0
            initp->addStmtsp(new AstAssign{
                flp,  //
                new AstVarRef{flp, preVscp, VAccess::WRITE},  //
                new AstConst{flp, AstConst::WidthedValue{}, static_cast<int>(width), 0}});
        }
        {  // tab.fill(0)
            AstCMethodHard* const callp = new AstCMethodHard{
                flp, new AstVarRef{flp, tabVtxp->vscp(), VAccess::WRITE}, VCMethod::UNPACKED_FILL};
            callp->addPinsp(new AstConst{flp, AstConst::BitFalse{}});
            callp->dtypeSetVoid();
            initp->addStmtsp(callp->makeStmt());
        }

        // Build the decoder logic
        AstAlways* const logicp = new AstAlways{flp, VAlwaysKwd::ALWAYS_COMB, nullptr, nullptr};
        combActivep->addProcsp(logicp);
        {  // tab[pre] = 0;
            logicp->addStmtsp(new AstAssign{
                flp,  //
                new AstArraySel{flp, new AstVarRef{flp, tabVtxp->vscp(), VAccess::WRITE},
                                new AstVarRef{flp, preVscp, VAccess::READ}},  //
                new AstConst{flp, AstConst::BitFalse{}}});
        }
        {  // tab[idx] = 1
            AstVarRef* const idxRefp = new AstVarRef{flp, idxVscp, VAccess::READ};
            logicp->addStmtsp(new AstAssign{
                flp,  //
                new AstArraySel{flp, new AstVarRef{flp, tabVtxp->vscp(), VAccess::WRITE},
                                idxRefp},  //
                new AstConst{flp, AstConst::BitTrue{}}});
            DfgAstRd* const astRdp = new DfgAstRd{dfg, idxRefp, scopep, false, false};
            astRdp->srcp(idxVtxp);
        }
        {  // pre = idx
            AstVarRef* const idxRefp = new AstVarRef{flp, idxVscp, VAccess::READ};
            logicp->addStmtsp(new AstAssign{flp,  //
                                            new AstVarRef{flp, preVscp, VAccess::WRITE},  //
                                            idxRefp});
            DfgAstRd* const astRdp = new DfgAstRd{dfg, idxRefp, scopep, false, false};
            astRdp->srcp(idxVtxp);
        }

        // Replace terms with ArraySels
        for (const auto& pair : val2Terms) {
            const uint32_t val = pair.first;
            const std::vector<Term>& terms = pair.second;
            // Create the ArraySel
            FileLine* const aflp = terms.front().m_vtxp->fileline();
            DfgArraySel* const aselp = new DfgArraySel{dfg, aflp, bitDType};
            aselp->fromp(tabVtxp);
            aselp->bitp(new DfgConst{dfg, aflp, width, val});
            // The inverted value, if needed
            DfgNot* notp = nullptr;
            // Repalce the terms
            for (const Term& term : terms) {
                if (term.m_inv) {
                    if (!notp) {
                        notp = new DfgNot{dfg, aflp, bitDType};
                        notp->srcp(aselp);
                    }
                    term.m_vtxp->replaceWith(notp);
                } else {
                    term.m_vtxp->replaceWith(aselp);
                }
                VL_DO_DANGLING(term.m_vtxp->unlinkDelete(dfg), term.m_vtxp);
            }
        }
    }
}
