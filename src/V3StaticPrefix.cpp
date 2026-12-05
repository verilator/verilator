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
// SPDX-FileCopyrightText: 2003-2026 Wilson Snyder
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
#include <unordered_map>
#include <vector>

//######################################################################
// Gather the longest static prefixes read and written

class StaticPrefixVisitor final : public VNVisitorConst {
    // TYPES
    // A longest static prefix: the grains [m_lo, m_hi) of a variable
    struct Prefix final {
        uint64_t m_lo;  // First grain
        uint64_t m_hi;  // One past the last grain
    };

    // STATE
    // Longest static prefixes read and written, by variable
    std::unordered_map<const AstVarScope*, std::vector<Prefix>> m_rds;
    std::unordered_map<const AstVarScope*, std::vector<Prefix>> m_wrs;

    // METHODS

    // Record the longest static prefix of an expression, walking down its static selects to the
    // variable they select from. If the expression is neither, visit its operands, which will
    // record the wider static prefixes under them.
    void record(AstNodeExpr* exprp) {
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
            if (const AstVarRef* const refp = VN_CAST(exprp, VarRef)) {
                const AstVarScope* const vscp = refp->varScopep();
                select(0, vscp->dtypep()->grains());
                const Prefix prefix{lo, hi};
                if (refp->access().isReadOrRW()) {
                    UASSERT_OBJ(lo != hi, refp, "Read entirely out of range");
                    m_rds[vscp].emplace_back(prefix);
                }
                if (refp->access().isWriteOrRW() && !vscp->varp()->ignoreSchedWrite()) {
                    m_wrs[vscp].emplace_back(prefix);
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
            } else if (const AstArraySel* const selp = VN_CAST(exprp, ArraySel)) {
                AstNodeExpr* const fromp = selp->fromp();
                const AstConst* const idxp = VN_CAST(selp->bitp(), Const);
                if (idxp && idxp->num().fitsInUInt()) {
                    const uint64_t grains = selp->dtypep()->grains();
                    select(idxp->num().toUInt() * grains, grains);
                    exprp = fromp;
                    continue;
                }
            } else if (const AstStructSel* const selp = VN_CAST(exprp, StructSel)) {
                AstNodeExpr* const fromp = selp->fromp();
                const AstMemberDType* const memberp = selp->memberp();
                if (VN_IS(memberp->parentp(), StructDType)) {
                    select(memberp->firstGrain(), memberp->grains());
                    exprp = fromp;
                    continue;
                }
            }
            // The longest static prefix, if any, is below
            iterateChildrenConst(exprp);
            return;
        }
    }

    // VISITORS
    void visit(AstVarRef* nodep) override { record(nodep); }
    void visit(AstSel* nodep) override { record(nodep); }
    void visit(AstArraySel* nodep) override { record(nodep); }
    void visit(AstStructSel* nodep) override { record(nodep); }
    // The writes listed by AstHidden may not happen, or may be partial, so must not hide reads
    void visit(AstHidden* nodep) override {
        iterateAndNextConstNull(nodep->rdsp());
        iterateAndNextConstNull(nodep->stmtsp());
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

    // CONSTRUCTOR
    explicit StaticPrefixVisitor(const AstNode* nodep) {
        iterateConst(const_cast<AstNode*>(nodep));
    }

public:
    // The variables of which grains are read but not written by the given node
    static std::unordered_set<const AstVarScope*> readNotWritten(const AstNode* nodep) {
        StaticPrefixVisitor visitor{nodep};
        std::unordered_set<const AstVarScope*> result;
        for (const auto& pair : visitor.m_rds) {
            // Sort and merge the prefixes written, in place
            std::vector<Prefix>& writes = visitor.m_wrs[pair.first];
            if (!writes.empty()) {
                std::sort(writes.begin(), writes.end(), [](const Prefix& a, const Prefix& b) {  //
                    return a.m_lo < b.m_lo;
                });
                size_t last = 0;  // Index of the last merged prefix
                for (size_t i = 1; i < writes.size(); ++i) {
                    if (writes[last].m_hi >= writes[i].m_lo) {
                        // Overlaps or adjoins, merge it
                        writes[last].m_hi = std::max(writes[last].m_hi, writes[i].m_hi);
                    } else {
                        // Does not overlap, keep new prefix
                        writes[++last] = writes[i];
                    }
                }
                writes.resize(last + 1);
            }
            // The merged writes are disjoint, so a read can only be fully covered by at most one.
            // If any read is not covered, the variable is read but not written, so is returned.
            for (const Prefix& read : pair.second) {
                const auto it = std::lower_bound(writes.begin(), writes.end(), read.m_hi,
                                                 [](const Prefix& prefix, uint64_t hi) {  //
                                                     return prefix.m_hi < hi;
                                                 });
                if (it == writes.end() || it->m_lo > read.m_lo) {
                    result.emplace(pair.first);
                    break;
                }
            }
        }
        return result;
    }
};

//######################################################################
// V3StaticPrefix class functions

std::unordered_set<const AstVarScope*> V3StaticPrefix::readNotWritten(const AstNode* nodep) {
    return StaticPrefixVisitor::readNotWritten(nodep);
}
