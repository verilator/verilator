// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Generic optimizations on a per function basis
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
// - Split assignments to wide locations with Concat/Extend on the RHS
//   at word boundaries:
//    foo = {l, r};
//   becomes (recursively):
//    foo[_:_] = r;
//    foo[_:_] = l;
//
// - Balance concatenation trees, e.g.:
//    {a, {b, {c, d}}
//   becomes:
//    {{a, b}, {c, d}}
//   Reality is more complex here, see the code.
//
//*************************************************************************

#include "V3PchAstMT.h"

#include "V3FuncOpt.h"

#include "V3Global.h"
#include "V3Stats.h"

VL_DEFINE_DEBUG_FUNCTIONS;

class BalanceConcatTree final {
    // STATELESS

    // We keep the expressions, together with their offsets within a concatenation tree
    struct Term final {
        AstNodeExpr* exprp = nullptr;
        size_t offset = 0;

        Term() = default;
        Term(AstNodeExpr* exprp, size_t offset)
            : exprp{exprp}
            , offset{offset} {}
    };

    // Recursive implementation of 'gatherTerms' below.
    static void gatherTermsRecursive(AstNodeExpr* exprp, std::vector<AstNodeExpr*>& terms) {
        if (AstConcat* const catp = VN_CAST(exprp, Concat)) {
            // Recursive case: gather sub terms, right to left
            gatherTermsRecursive(catp->rhsp(), terms);
            gatherTermsRecursive(catp->lhsp(), terms);
            return;
        }
        if (AstExtend* const extp = VN_CAST(exprp, Extend)) {
            // Recursive case: gather sub terms, right to left
            gatherTermsRecursive(extp->lhsp(), terms);
            terms.emplace_back(extp);
            return;
        }

        // Base case: different operation
        terms.emplace_back(exprp);
    }

    // Gather terms in the tree rooted at the given node.
    // Results are right to left, that is, index 0 in the returned vector
    // is the rightmost term, index size()-1 is the leftmost term.
    // If a term is an AstExtend, it represents the extension part only.
    static std::vector<AstNodeExpr*> gatherTerms(AstNodeExpr* rootp) {
        std::vector<AstNodeExpr*> terms;
        if (AstConcat* const catp = VN_CAST(rootp, Concat)) {
            gatherTermsRecursive(catp->rhsp(), terms);
            gatherTermsRecursive(catp->lhsp(), terms);
        } else if (AstExtend* const extp = VN_CAST(rootp, Extend)) {
            gatherTermsRecursive(extp->lhsp(), terms);
            terms.emplace_back(extp);
        } else {
            rootp->v3fatalSrc("Unexpected node type");
        }
        return terms;
    }

    // Construct a balanced concatenation from the given terms,
    // between indices begin (inclusive), and end (exclusive).
    // Note term[end].offset must be valid. term[end].vtxp is
    // never referenced.
    static AstNodeExpr* construct(const std::vector<Term>& terms, const size_t begin,
                                  const size_t end) {
        UASSERT(end < terms.size(), "Invalid end");
        UASSERT(begin < end, "Invalid range");
        // Base case: just return the term
        if (end == begin + 1) return terms[begin].exprp;

        // Recursive case:
        // Compute the mid-point, trying to create roughly equal width intermediates
        const size_t width = terms[end].offset - terms[begin].offset;
        const size_t midOffset = width / 2 + terms[begin].offset;
        const auto beginIt = terms.begin() + begin;
        const auto endIt = terms.begin() + end;
        const auto midIt = std::lower_bound(beginIt + 1, endIt - 1, midOffset,  //
                                            [&](const Term& term, size_t value) {  //
                                                return term.offset < value;
                                            });
        const size_t mid = begin + std::distance(beginIt, midIt);
        UASSERT(begin < mid && mid < end, "Must make some progress");
        // Construct the subtrees
        AstNodeExpr* const rhsp = construct(terms, begin, mid);
        AstNodeExpr* const lhsp = construct(terms, mid, end);
        // Construct new node
        AstNodeExpr* newp = new AstConcat{lhsp->fileline(), lhsp, rhsp};
        newp->user1(true);  // Must not attempt to balance again.
        return newp;
    }

    // Returns replacement node, or nullptr if no change
    static AstConcat* balance(AstNodeExpr* const rootp) {
        UINFO(9, "balanceConcat " << rootp);
        // Gather all input vertices of the tree
        const std::vector<AstNodeExpr*> exprps = gatherTerms(rootp);
        // Don't bother with trivial trees
        if (exprps.size() <= 3) return nullptr;
        // Don't do it if any of the terms are impure
        for (AstNodeExpr* const exprp : exprps) {
            if (!exprp->isPure()) return nullptr;
        }

        // Construct the terms Vector that we are going to do processing on
        std::vector<Term> terms(exprps.size() + 1);
        // These are redundant (constructor does the same), but here they are for clarity
        terms[0].offset = 0;
        terms[exprps.size()].exprp = nullptr;
        for (size_t i = 0; i < exprps.size(); ++i) {
            AstNodeExpr* const exprp = [&]() -> AstNodeExpr* {
                if (AstExtend* const extp = VN_CAST(exprps[i], Extend)) {
                    const int width = extp->width() - extp->lhsp()->width();
                    return new AstConst{extp->fileline(), AstConst::WidthedValue{}, width, 0};
                }
                return exprps[i]->cloneTreePure(false);
            }();
            terms[i].exprp = exprp;
            terms[i + 1].offset = terms[i].offset + exprp->width();
        }

        // Round 1: try to create terms ending on VL_EDATASIZE boundaries.
        // This ensures we pack bits within a VL_EDATASIZE first is possible,
        // and then hopefully we can just assemble VL_EDATASIZE words afterward.
        std::vector<Term> terms2;
        {
            terms2.reserve(terms.size());

            size_t begin = 0;  // Start of current range considered
            size_t end = 0;  // End of current range considered
            size_t offset = 0;  // Offset of current range considered

            // Create a term from the current range
            const auto makeTerm = [&]() {
                AstNodeExpr* const exprp = construct(terms, begin, end);
                terms2.emplace_back(exprp, offset);
                offset += exprp->width();
                begin = end;
            };

            // Create all terms ending on a boundary.
            while (++end < terms.size() - 1) {
                if (terms[end].offset % VL_EDATASIZE == 0) makeTerm();
            }
            // Final term. Loop condition above ensures this always exists,
            // and might or might not be on a boundary.
            makeTerm();
            // Sentinel term
            terms2.emplace_back(nullptr, offset);
            // should have ended up with the same number of bits at least...
            UASSERT(terms2.back().offset == terms.back().offset, "Inconsistent terms");
        }

        // Round 2: Combine the partial terms
        return VN_AS(construct(terms2, 0, terms2.size() - 1), Concat);
    }

public:
    static AstNodeExpr* apply(AstNodeExpr* nodep) {
        if (!v3Global.opt.fFuncBalanceCat()) return nullptr;
        if (nodep->user1()) return nullptr;  // Created by us, don't try to balance again
        if (VN_IS(nodep->backp(), Concat)) return nullptr;  // Not root of tree
        if (VN_IS(nodep->backp(), Extend)) return nullptr;  // Not root of tree
        AstNodeExpr* const exprp = balance(nodep);
        if (exprp) exprp->user1(true);  // Must not attempt again.
        return exprp;
    }
};

struct FuncOptStats final {
    // STATE - Statistic tracking
    VDouble0 m_balancedConcats;  // Number of concatenations balanced
    VDouble0 m_concatSplits;  // Number of splits in assignments with Concat on RHS
    VDouble0 m_assertCtlEliminated;  // Number of redundant assertCtlGet/assertOn calls eliminated

    FuncOptStats() = default;
    ~FuncOptStats() {
        V3Stats::addStat("Optimizations, FuncOpt concat trees balanced", m_balancedConcats);
        V3Stats::addStat("Optimizations, FuncOpt concat splits", m_concatSplits);
        V3Stats::addStat("Optimizations, FuncOpt assertCtlGet eliminated", m_assertCtlEliminated);
    }
};

// Hoist invariant VerilatedContext::assertCtlGet(..., ASSERT_CTL_ON) and assertOn()
// queries to function-local variables when a function cannot mutate assertion control.
class HoistAssertCtlVisitor final : public VNVisitorConst {
    struct ExprGroup final {
        std::string text;
        std::vector<AstCExpr*> exprps;
    };

    std::vector<ExprGroup> m_groups;
    std::unordered_map<std::string, size_t> m_groupIndex;
    bool m_canHoist = true;

    static bool isHoistableAssertCtl(AstCExpr* nodep, std::string& textOut) {
        if (!nodep->isPure()) return false;
        const AstText* const textp = VN_CAST(nodep->nodesp(), Text);
        if (!textp || textp->nextp()) return false;
        const std::string& text = textp->text();
        static const std::string ASSERT_ON_STR = "vlSymsp->_vm_contextp__->assertOn()";
        static const std::string CTL_PREFIX = "(vlSymsp->_vm_contextp__->assertCtlGet<";
        static const std::string CTL_MID = ">(VerilatedAssertCtlQuery::";
        static const std::string CTL_SUFFIX = "))";
        if (text == ASSERT_ON_STR) {
            textOut = text;
            return true;
        }
        if (text.size() > CTL_PREFIX.size() + CTL_MID.size() + CTL_SUFFIX.size()
            && text.compare(0, CTL_PREFIX.size(), CTL_PREFIX) == 0
            && text.find(CTL_MID, CTL_PREFIX.size()) != std::string::npos
            && text.compare(text.size() - CTL_SUFFIX.size(), CTL_SUFFIX.size(), CTL_SUFFIX) == 0) {
            textOut = text;
            return true;
        }
        return false;
    }

    // Any call, raw C statement, inline user C, suspend point, or impure CExpr could
    // mutate VerilatedContext assertion control state or cross a simulation boundary.
    void visit(AstNodeCCall*) override { m_canHoist = false; }
    void visit(AstCStmt*) override { m_canHoist = false; }
    void visit(AstCStmtUser*) override { m_canHoist = false; }
    void visit(AstCExprUser*) override { m_canHoist = false; }
    void visit(AstCAwait*) override { m_canHoist = false; }
    void visit(AstFork*) override { m_canHoist = false; }
    void visit(AstCFunc*) override { m_canHoist = false; }
    void visit(AstCExpr* nodep) override {
        if (!m_canHoist) return;
        if (!nodep->isPure()) {
            m_canHoist = false;
            return;
        }
        std::string text;
        if (isHoistableAssertCtl(nodep, text)) {
            const auto it = m_groupIndex.find(text);
            if (it == m_groupIndex.end()) {
                m_groupIndex.emplace(text, m_groups.size());
                m_groups.push_back(ExprGroup{std::move(text), {nodep}});
            } else {
                m_groups[it->second].exprps.push_back(nodep);
            }
        }
        iterateChildrenConst(nodep);
    }
    void visit(AstNode* nodep) override {
        if (!m_canHoist) return;
        iterateChildrenConst(nodep);
    }

    HoistAssertCtlVisitor() = default;

public:
    static void apply(FuncOptStats& stats, AstCFunc* funcp) {
        if (funcp->isCoroutine() || !funcp->stmtsp()) return;
        HoistAssertCtlVisitor visitor;
        visitor.iterateAndNextConstNull(funcp->stmtsp());
        if (!visitor.m_canHoist) return;

        size_t hoistIdx = 0;
        AstAssign* initsp = nullptr;
        for (const ExprGroup& group : visitor.m_groups) {
            if (group.exprps.size() < 2) continue;
            AstCExpr* const firstp = group.exprps.front();
            FileLine* const flp = firstp->fileline();
            AstVar* const varp = new AstVar{flp, VVarType::BLOCKTEMP,
                                            "__VassertOn_" + std::to_string(hoistIdx++),
                                            firstp->dtypep()};
            varp->funcLocal(true);
            varp->noReset(true);
            varp->noSubst(true);
            funcp->addVarsp(varp);

            AstCExpr* const initExprp = firstp->cloneTreePure(false);
            AstAssign* const assignp
                = new AstAssign{flp, new AstVarRef{flp, varp, VAccess::WRITE}, initExprp};
            initsp = AstNode::addNext(initsp, assignp);

            for (AstCExpr* const exprp : group.exprps) {
                exprp->replaceWith(new AstVarRef{exprp->fileline(), varp, VAccess::READ});
                VL_DO_DANGLING(exprp->deleteTree(), exprp);
            }
            stats.m_assertCtlEliminated += group.exprps.size() - 1;
        }
        if (initsp) funcp->prependStmtsp(initsp);
    }
};

class FuncOptVisitor final : public VNVisitor {
    // NODE STATE
    //  AstNodeAssign::user()     -> bool.  Already checked, safe to split. Omit expensive check.
    //  AstConcat::user()         -> bool.  Already balanced.

    // STATE
    FuncOptStats& m_stats;  // Statistics

    // True for e.g.: foo = foo >> 1; or foo[foo[0]] = ...;
    static bool readsLhs(AstNodeAssign* nodep) {
        // It is expected that the number of vars written on the LHS is very small (should be 1).
        std::unordered_set<const AstVar*> lhsWrVarps;
        std::unordered_set<const AstVar*> lhsRdVarps;
        nodep->lhsp()->foreach([&](const AstVarRef* refp) {
            if (refp->access().isWriteOrRW()) lhsWrVarps.emplace(refp->varp());
            if (refp->access().isReadOrRW()) lhsRdVarps.emplace(refp->varp());
        });

        // Common case of 1 variable on the LHS - special handling for speed
        if (lhsWrVarps.size() == 1) {
            const AstVar* const lhsWrVarp = *lhsWrVarps.begin();
            // Check Rhs doesn't read the written var
            const bool rhsReadsWritten = nodep->rhsp()->exists([=](const AstVarRef* refp) {  //
                return refp->varp() == lhsWrVarp;
            });
            if (rhsReadsWritten) return true;
            // Check Lhs doesn't read the written var
            return lhsRdVarps.count(lhsWrVarp);
        }

        // Generic case of multiple vars written on LHS
        // TODO: this might be impossible due to earlier transforms, not sure
        // Check Rhs doesn't read the written vars
        const bool rhsReadsWritten = nodep->rhsp()->exists([&](const AstVarRef* refp) {  //
            return lhsWrVarps.count(refp->varp());
        });
        if (rhsReadsWritten) return true;
        // Check Lhs doesn't read the written vars
        for (const AstVar* const lhsWrVarp : lhsWrVarps) {
            if (lhsRdVarps.count(lhsWrVarp)) return true;
        }
        return false;
    }

    // METHODS
    // Split wide assignments with a wide concatenation on the RHS.
    // Returns true if 'nodep' was deleted
    bool splitConcat(AstNodeAssign* nodep) {
        UINFO(9, "splitConcat " << nodep);
        AstNodeExpr* const rhsp = nodep->rhsp();
        // Only care about concatenations an zero extend on the RHS
        if (!VN_IS(rhsp, Concat) && !VN_IS(rhsp, Extend)) return false;
        // Will need the LHS
        AstNodeExpr* lhsp = nodep->lhsp();
        if (!VN_IS(lhsp->dtypep()->skipRefp(), QueueDType))
            UASSERT_OBJ(lhsp->width() == rhsp->width(), nodep, "Inconsistent assignment");
        // Only consider pure assignments. Nodes inserted below are safe.
        if (!nodep->user1() && (!lhsp->isPure() || !rhsp->isPure())) return false;
        // Do not split assignments to SC variables, they cannot be assigned in parts
        if (lhsp->exists([](AstVarRef* refp) { return refp->varp()->isSc(); })) return false;
        // Check for a Sel on the LHS if present, and skip over it
        uint32_t lsb = 0;
        if (AstSel* const selp = VN_CAST(lhsp, Sel)) {
            if (AstConst* const lsbp = VN_CAST(selp->lsbp(), Const)) {
                lhsp = selp->fromp();
                lsb = lsbp->toUInt();
            } else {
                // Don't optimize if it's a variable select
                return false;
            }
        }
        // No need to split assignments targeting storage smaller than a machine register
        if (lhsp->width() <= VL_QUADSIZE) return false;

        // If it's a concat straddling a word boundary, try to split it.
        // The next visit on the new nodes will split it recursively.
        // Otherwise, keep the original assignment.
        const int lsbWord = lsb / VL_EDATASIZE;
        const int msbWord = (lsb + rhsp->width() - 1) / VL_EDATASIZE;
        if (lsbWord == msbWord) return false;

        // If the RHS reads the LHS, we can't actually do this. Nodes inserted below are safe.
        if (!nodep->user1() && readsLhs(nodep)) return false;

        // Ok, actually split it now
        UINFO(5, "splitConcat optimizing " << nodep);
        ++m_stats.m_concatSplits;
        // The 2 parts and their offsets
        AstNodeExpr* const rrp = [rhsp]() -> AstNodeExpr* {
            if (AstConcat* const catp = VN_CAST(rhsp, Concat)) {
                return catp->rhsp()->unlinkFrBack();
            }
            return VN_AS(rhsp, Extend)->lhsp()->unlinkFrBack();
        }();
        AstNodeExpr* const rlp = [rhsp, rrp]() -> AstNodeExpr* {
            if (AstConcat* const catp = VN_CAST(rhsp, Concat)) {
                return catp->lhsp()->unlinkFrBack();
            }
            const int lWidth = rhsp->width() - rrp->width();
            return new AstConst{rhsp->fileline(), AstConst::WidthedValue{}, lWidth, 0};
        }();
        const int rLsb = lsb;
        const int lLsb = lsb + rrp->width();
        // Insert the 2 assignment right after the original. They will be visited next.
        AstAssign* const arp = new AstAssign{
            nodep->fileline(),
            new AstSel{lhsp->fileline(), lhsp->cloneTreePure(false), rLsb, rrp->width()}, rrp};
        AstAssign* const alp = new AstAssign{
            nodep->fileline(),
            new AstSel{lhsp->fileline(), lhsp->unlinkFrBack(), lLsb, rlp->width()}, rlp};
        nodep->addNextHere(arp);
        arp->addNextHere(alp);
        // Safe to split these.
        arp->user1(true);
        alp->user1(true);
        // Nuke what is left
        VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
        return true;
    }

    // VISIT
    void visit(AstNodeAssign* nodep) override {
        // TODO: Only thing remaining inside functions should be AstAssign (that is, an actual
        //       assignment statement), but we stil use AstAssignW, AstAssignDly, and all, fix.
        iterateChildren(nodep);

        if (v3Global.opt.fFuncSplitCat()) {
            if (splitConcat(nodep)) return;  // Must return here, in case more code is added below
        }
    }

    void visit(AstConcat* nodep) override {
        if (AstNodeExpr* const newp = BalanceConcatTree::apply(nodep)) {
            UINFO(5, "balanceConcat optimizing " << nodep);
            ++m_stats.m_balancedConcats;
            nodep->replaceWith(newp);
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
            return;  // The new node will be iterated next
        }
        iterateChildren(nodep);
    }

    void visit(AstExtend* nodep) override {
        if (AstNodeExpr* const newp = BalanceConcatTree::apply(nodep)) {
            UINFO(5, "balanceConcat optimizing " << nodep);
            ++m_stats.m_balancedConcats;
            nodep->replaceWith(newp);
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
            return;  // The new node will be iterated next
        }
        iterateChildren(nodep);
    }

    void visit(AstNode* nodep) override { iterateChildren(nodep); }

    // CONSTRUCTORS
    explicit FuncOptVisitor(FuncOptStats& stats, AstCFunc* funcp)
        : m_stats{stats} {
        iterateChildren(funcp);
        HoistAssertCtlVisitor::apply(stats, funcp);
    }

public:
    static void apply(FuncOptStats& stats, AstCFunc* funcp) { FuncOptVisitor{stats, funcp}; }
};

//######################################################################

void V3FuncOpt::funcOptAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    {
        // NODE STATE
        //  AstNode::user1()     -> bool.  Processed
        const VNUser1InUse user1InUse;
        FuncOptStats stats;
        for (AstNodeModule* const modp : nodep->modulespList()) {
            for (AstNode* const stmtp : modp->stmtspList()) {
                if (AstCFunc* const cfuncp = VN_CAST(stmtp, CFunc)) {
                    FuncOptVisitor::apply(stats, cfuncp);
                }
            }
        }
    }
    V3Global::dumpCheckGlobalTree("funcopt", 0, dumpTreeEitherLevel() >= 3);
}
