// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Longest static prefixes of expressions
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
//
// The longest static prefix of an expression (IEEE 1800-2023 11.5.3) is the
// part of a variable it selects that is known after elaboration. For example,
// the longest static prefix of 'a.b[i][2]' is 'a.b'.
//
// Prefixes are represented as ranges of the grains of the variable (see
// AstNodeDType::grains()), so two prefixes of a variable overlap when their
// ranges do.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3StaticPrefix.h"

#include <algorithm>
#include <limits>
#include <unordered_set>

//######################################################################
// Gather the longest static prefixes referenced

class StaticPrefixVisitor final : public VNVisitorConst {
    // STATE
    V3StaticPrefix& m_result;  // Grains referenced, by variable

    std::vector<AstVarRef*>* const m_callRefsp;  // Non-local references for scheduling
    std::unordered_set<AstCFunc*> m_seen;  // Functions already visited for this process
    bool m_inCall = false;  // Visiting a callee whose locals are private to the call

    // METHODS

    // Record the longest static prefix of an expression by walking down its static selects to
    // the variable. Below a non-static select, the reference is not 'exact'. Any other
    // expression is not a prefix, so record the prefixes within its operands.
    void record(AstNodeExpr* exprp, bool exact) {
        // The grains [lo, hi) of 'exprp' accessed, less any part statically out of range
        uint64_t lo = 0;
        uint64_t hi = std::numeric_limits<uint64_t>::max();
        // Given 'exprp' is a select of the 'width' grains at 'offset' of the expression
        // it selects from, convert current [lo, hi) to grains of the selected from expression.
        // Any part past 'width' is selected out of range, and is dropped so it does not alias
        // the grains following 'exprp'.
        const auto select = [&](uint64_t offset, uint64_t width) -> void {
            lo = offset + std::min(lo, width);
            hi = offset + std::min(hi, width);
        };
        while (true) {
            if (AstVarRef* const refp = VN_CAST(exprp, VarRef)) {
                if (m_inCall) {
                    if (refp->varp()->isFuncLocal()) return;
                    m_callRefsp->push_back(refp);
                }
                AstVarScope* const vscp = refp->varScopep();
                select(0, vscp->dtypep()->grains());
                const VIntervalSet<uint64_t> grains{lo, hi};
                if (grains.empty()) return;  // Omit if entirely out of range
                V3StaticPrefix::Refs& refs = m_result.m_varRefs[vscp];
                if (refp->access().isReadOnly()) {
                    refs.m_mayRdFirst.add(grains.minus(refs.m_mayWr).minus(refs.m_mayRw));
                    refs.m_mayRd.add(grains);
                    if (exact) refs.m_defRd.add(grains);
                } else if (refp->access().isRW()) {
                    refs.m_mayRw.add(grains);
                    if (exact) refs.m_defRw.add(grains);
                } else {
                    refs.m_mayWr.add(grains);
                    if (exact) refs.m_defWr.add(grains);
                }
                return;
            } else if (const AstSel* const selp = VN_CAST(exprp, Sel)) {
                AstNodeExpr* const fromp = selp->fromp();
                const AstConst* const lsbp = VN_CAST(selp->lsbp(), Const);
                if (lsbp && lsbp->num().fitsInUInt()) {
                    select(lsbp->num().toUInt(), selp->widthConst());
                    exprp = fromp;
                    continue;
                }
                record(fromp, false);
                iterateConst(selp->lsbp());
                return;
            } else if (const AstArraySel* const selp = VN_CAST(exprp, ArraySel)) {
                AstNodeExpr* const fromp = selp->fromp();
                const AstConst* const idxp = VN_CAST(selp->bitp(), Const);
                if (idxp && idxp->num().fitsInUInt()) {
                    const uint64_t grains = selp->dtypep()->grains();
                    select(idxp->num().toUInt() * grains, grains);
                    exprp = fromp;
                    continue;
                }
                record(fromp, false);
                iterateConst(selp->bitp());
                return;
            } else if (const AstStructSel* const selp = VN_CAST(exprp, StructSel)) {
                AstNodeExpr* const fromp = selp->fromp();
                const AstMemberDType* const memberp = selp->memberp();
                if (VN_IS(memberp->parentp(), StructDType)) {
                    select(memberp->firstGrain(), memberp->grains());
                    exprp = fromp;
                    continue;
                }
                record(fromp, false);
                return;
            } else if (const AstNodeSel* const selp = VN_CAST(exprp, NodeSel)) {
                // Selects from dynamically sized containers are never static
                record(selp->fromp(), false);
                iterateConst(selp->bitp());
                return;
            }
            iterateChildrenConst(exprp);
            return;
        }
    }

    // VISITORS
    void visit(AstCCall* nodep) override {
        iterateChildrenConst(nodep);
        AstCFunc* const funcp = nodep->funcp();
        if (!m_callRefsp || !funcp->recursive() || !m_seen.insert(funcp).second) return;
        // Keep the caller's prior writes visible when a nested call reads them back.
        VL_RESTORER(m_inCall);
        m_inCall = true;
        iterateChildrenConst(funcp);
    }
    void visit(AstVarRef* nodep) override { record(nodep, true); }
    void visit(AstSel* nodep) override { record(nodep, true); }
    void visit(AstNodeSel* nodep) override { record(nodep, true); }
    void visit(AstStructSel* nodep) override { record(nodep, true); }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    // CONSTRUCTOR
    StaticPrefixVisitor(AstNode* nodep, V3StaticPrefix& result, std::vector<AstVarRef*>* callRefsp)
        : m_result{result}
        , m_callRefsp{callRefsp} {
        iterateConstNull(nodep);
    }
};

//######################################################################
// V3StaticPrefix class functions

V3StaticPrefix::V3StaticPrefix(AstNode* nodep, std::vector<AstVarRef*>* callRefsp) {
    StaticPrefixVisitor{nodep, *this, callRefsp};
}
