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
// - Hoist invariant assertion control queries (VerilatedContext::assertCtlGet
//   and assertOn) within functions that cannot mutate assertion control state,
//   placing each hoisted load at the lowest common enclosing scope without
//   speculatively lifting out of cold branches. Cold $display/$stop statements
//   may still mutate the state, so a hoisted value is reloaded after them, but
//   only if the query may be evaluated again afterwards.
//
//*************************************************************************

#include "V3PchAstMT.h"

#include "V3FuncOpt.h"

#include "V3Global.h"
#include "V3InstrCount.h"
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
    VDouble0 m_assertCtlEliminated;  // Gross assertCtlGet/assertOn queries commoned into temps
    VDouble0 m_assertCtlReloads;  // Temp reloads inserted after cold barriers (not deducted above)

    FuncOptStats() = default;
    ~FuncOptStats() {
        V3Stats::addStat("Optimizations, FuncOpt concat trees balanced", m_balancedConcats);
        V3Stats::addStat("Optimizations, FuncOpt concat splits", m_concatSplits);
        V3Stats::addStat("Optimizations, FuncOpt assertCtl queries eliminated",
                         m_assertCtlEliminated);
        V3Stats::addStat("Optimizations, FuncOpt assertCtl query reloads", m_assertCtlReloads);
    }
};

//######################################################################
// Hoist invariant assertion control queries (VerilatedContext::assertCtlGet
// and assertOn) within functions that cannot mutate assertion control state.

// Counts assertion control queries, stopping at any call (which blocks hoisting)
class FuncOptAssertCtlScreenVisitor final : public VNVisitorConst {
    // STATE
    size_t m_queries = 0;  // Number of assertion control queries
    bool m_hasCall = false;  // Function contains a call

    // VISITORS
    void visit(AstNodeCCall*) override { m_hasCall = true; }
    void visit(AstCExpr* nodep) override {
        if (nodep->isAssertCtl()) ++m_queries;
        iterateChildrenConst(nodep);
    }
    void visit(AstNode* nodep) override {
        if (!m_hasCall) iterateChildrenConst(nodep);
    }

public:
    // CONSTRUCTORS
    explicit FuncOptAssertCtlScreenVisitor(AstCFunc* funcp) {
        iterateAndNextConstNull(funcp->stmtsp());
    }
    // Only a repeated query in a function without calls can be hoisted
    bool mayHoist() const { return !m_hasCall && m_queries >= 2; }
};

// Hoists repeated assertion control queries of one function into temporaries, loaded at the
// lowest common enclosing scope (function entry or AstIf branch) of their uses, and reloaded
// after each run of adjacent cold $display/$stop statements within that scope, if a use of the
// temporary may execute after that run.
//
// Query occurrences and barriers (runs of cold $display/$stop) are numbered in visit order.
// Statements execute in visit order, except within an AstLoop, the only back edge (AstJumpGo
// only jumps forward, to the end of its AstJumpBlock), and within an AstExprStmt, whose
// statements may execute before sibling operands visited earlier (C++ operand order is
// unspecified, and V3Premit may move operands into earlier statements). Elsewhere a use visited
// before a barrier executes before it, so a reload is needed only if the barrier is numbered
// before the last use. A barrier within an AstLoop or AstExprStmt keeps its reloads regardless
// of visit order. Adjacent barriers form one run only if no query occurrence lies between them.
class FuncOptAssertCtlVisitor final : public VNVisitorConst {
    // STATE
    // Insertion scope; scopes form a tree indexed into m_scopes, root (index 0) is the function
    struct Scope final {
        AstNode* ownerp;  // AstCFunc (entry) or AstIf (branch)
        bool isElse;  // For AstIf: false = thensp, true = elsesp
        size_t parent;  // Index of enclosing scope (root: itself)
        size_t depth;  // Number of enclosing scopes
        // 1 + depth of the deepest statically unlikely branch (BP_LIKELY else / BP_UNLIKELY
        // then) at or above this scope, 0 if none
        size_t coldDepth;
        size_t end = 0;  // One past the last scope within this one (scopes are in DFS order)
    };

    struct ExprGroup final {
        std::vector<AstCExpr*> exprps;  // Occurrences of identical assertion control query
        size_t lca;  // Lowest common ancestor scope of the occurrences
        size_t lastSeq;  // Visit order number of the last occurrence
        bool hasColdHoist = false;  // True if hoisting to LCA would lift out of a cold branch
        ExprGroup(AstCExpr* exprp, size_t lca, size_t seq)
            : exprps{exprp}
            , lca{lca}
            , lastSeq{seq} {}
    };

    // Run of adjacent cold AstStop/AstDisplay statements, after which hoisted temps are reloaded
    struct ColdBarrier final {
        AstNodeStmt* lastp;  // Last statement of the run
        size_t scope;  // Scope of the run
        size_t seq;  // Visit order number of the last statement of the run
        // True if within an AstLoop or AstExprStmt; keep reloads regardless of visit order
        bool orderUnknown;
        ColdBarrier(AstNodeStmt* lastp, size_t scope, size_t seq, bool orderUnknown)
            : lastp{lastp}
            , scope{scope}
            , seq{seq}
            , orderUnknown{orderUnknown} {}
    };

    std::vector<ExprGroup> m_groups;  // Groups of identical assertion control queries
    // Query text and dtype -> index in m_groups. The dtype is part of the key, as V3Const may
    // fold an expression to a query while keeping the expression's dtype.
    std::map<std::pair<std::string, const AstNodeDType*>, size_t> m_groupIndex;
    std::vector<Scope> m_scopes;  // All scopes seen
    size_t m_curScope = 0;  // Current scope
    std::vector<ColdBarrier> m_coldBarriers;  // All cold barriers, in visit order
    size_t m_seq = 0;  // Last visit order number given to a query occurrence or barrier
    bool m_canHoist = true;  // False if function may mutate assertion control or call out
    bool m_inWith = false;  // True while inside an AstWith lambda body
    // True while inside an AstLoop or AstExprStmt, where visit order is not execution order
    bool m_orderUnknown = false;
    bool m_inColdDisplay = false;  // True while inside the arguments of a cold AstDisplay
    size_t m_coldDisplayTimes = 0;  // Number of $time/$realtime seen in cold AstDisplay arguments
    // Predictions V3Branch will give AstIfs that have none yet
    const V3InstrCount::Predictions& m_predictions;
    // Data type -> true if it holds a bounded queue (see hasBoundedQueue)
    std::unordered_map<const AstNodeDType*, bool> m_boundedQueueDTypes;

    // METHODS
    bool inCold() const { return m_scopes[m_curScope].coldDepth; }

    // Ancestor of scope 'idx' at 'depth' (not deeper than idx)
    size_t ancestorAt(size_t idx, size_t depth) const {
        while (m_scopes[idx].depth > depth) idx = m_scopes[idx].parent;
        return idx;
    }

    // O(depth) walk, done once per query occurrence
    size_t lowestCommonAncestor(size_t a, size_t b) const {
        a = ancestorAt(a, m_scopes[b].depth);
        b = ancestorAt(b, m_scopes[a].depth);
        while (a != b) {
            a = m_scopes[a].parent;
            b = m_scopes[b].parent;
        }
        return a;
    }

    void pushScope(AstIf* ifp, bool isElse, bool isCold) {
        const Scope& cur = m_scopes[m_curScope];
        const size_t depth = cur.depth + 1;
        m_scopes.push_back(
            Scope{ifp, isElse, m_curScope, depth, isCold ? depth + 1 : cur.coldDepth});
        m_curScope = m_scopes.size() - 1;
    }

    void recordExpr(AstCExpr* nodep) {
        // Queries in a with lambda body are left in place
        if (m_inWith) return;
        const AstText* const textp = VN_CAST(nodep->nodesp(), Text);
        UASSERT_OBJ(textp, nodep, "assertCtl query should be a single AstText");
        UASSERT_OBJ(!textp->nextp(), nodep, "assertCtl query should be a single AstText");
        const size_t seq = ++m_seq;
        // Constructs the key in place, without a temporary
        const auto pair = m_groupIndex.emplace(
            std::piecewise_construct, std::forward_as_tuple(textp->text(), nodep->dtypep()),
            std::forward_as_tuple(m_groups.size()));
        if (pair.second) {
            m_groups.emplace_back(nodep, m_curScope, seq);
            return;
        }
        ExprGroup& group = m_groups[pair.first->second];
        group.exprps.push_back(nodep);
        group.lastSeq = seq;
        const size_t lca = lowestCommonAncestor(group.lca, m_curScope);
        // Hoisting lifts out of a cold branch strictly below the new LCA on either side
        const size_t lcaColdLimit = m_scopes[lca].depth + 1;
        if (m_scopes[group.lca].coldDepth > lcaColdLimit
            || m_scopes[m_curScope].coldDepth > lcaColdLimit) {
            group.hasColdHoist = true;
        }
        group.lca = lca;
    }  // LCOV_EXCL_LINE -- GCC cleanup artifact

    void recordColdBarrier(AstNodeStmt* nodep) {
        const size_t seq = ++m_seq;
        // A barrier directly following the previous one, with no query occurrence between them
        // (e.g. in its own arguments), needs only a single reload after both
        if (!m_coldBarriers.empty() && m_coldBarriers.back().lastp->nextp() == nodep
            && m_coldBarriers.back().seq + 1 == seq) {
            m_coldBarriers.back().lastp = nodep;
            m_coldBarriers.back().seq = seq;
            return;
        }
        m_coldBarriers.emplace_back(nodep, m_curScope, seq, m_orderUnknown);
    }

    // VISITORS
    // Calls are excluded by FuncOptAssertCtlScreenVisitor. Any raw C statement, inline user
    // C, flush/finish/readmem/writemem/warn callback, fork disable, external command,
    // hardcoded C function, impure hardcoded C method, operation on a value holding a bounded
    // queue (even as an element or member), or impure CExpr could mutate assertion control
    // state or execute another process/callback. So can anything reaching the
    // user-overridable VL_PRINTF ($display, $printtimescale, $dumpvars, $stacktrace) or
    // sc_time_stamp/vl_time_stamp64 ($time, $realtime), SystemC port read()/write(), or a
    // VL_FATAL_MT that continues after a returning user vl_fatal ($test/$value$plusargs,
    // $sscanf/$fscanf, oversized stream to string). Other VL_FATAL_MT paths are assumed not to
    // return. Cold $display/$stop are allowed, with a reload after them.
    void visit(AstCStmt*) override { m_canHoist = false; }
    void visit(AstCStmtUser*) override { m_canHoist = false; }
    void visit(AstCExprUser*) override { m_canHoist = false; }
    void visit(AstFFlush*) override { m_canHoist = false; }
    void visit(AstFinish*) override { m_canHoist = false; }
    void visit(AstFinishFork*) override { m_canHoist = false; }
    void visit(AstDisableFork*) override { m_canHoist = false; }
    void visit(AstSystemT*) override { m_canHoist = false; }
    void visit(AstSystemF*) override { m_canHoist = false; }
    void visit(AstNodeReadWriteMem*) override { m_canHoist = false; }
    void visit(AstPrintTimeScale*) override { m_canHoist = false; }
    void visit(AstDumpCtl*) override { m_canHoist = false; }
    void visit(AstStackTraceT*) override { m_canHoist = false; }
    void visit(AstTestPlusArgs*) override { m_canHoist = false; }
    void visit(AstValuePlusArgs*) override { m_canHoist = false; }
    void visit(AstSScanF*) override { m_canHoist = false; }
    void visit(AstFScanF*) override { m_canHoist = false; }
    void visit(AstCFuncHard*) override { m_canHoist = false; }  // Every VCFunction is impure
    void visit(AstCvtPackString* nodep) override {
        if (!m_canHoist) return;
        // VL_CVT_PACK_STR_NR (stream to string) has a VL_FATAL_MT size check
        if (VN_IS(nodep->lhsp()->dtypep()->skipRefp(), StreamDType)) {
            m_canHoist = false;
            return;
        }
        iterateChildrenConst(nodep);
    }
    void visit(AstNodeVarRef* nodep) override {
        if (!m_canHoist) return;
        // SystemC port access calls read()/write() on user channels
        if (nodep->varp()->isSc()) {
            m_canHoist = false;
            return;
        }
        visitNode(nodep);
    }
    void visit(AstTime*) override { visitTime(); }
    void visit(AstTimeD*) override { visitTime(); }
    void visitTime() {
        // Within cold $display arguments, the reload after the display follows the call;
        // visit(AstDisplay) checks for queries evaluated in the same arguments
        if (m_inColdDisplay) {
            ++m_coldDisplayTimes;
        } else {
            m_canHoist = false;
        }
    }
    void visit(AstDisplay* nodep) override {
        if (!m_canHoist) return;
        // V3Premit appends AstFFlush after AstDisplay when --autoflush is enabled,
        // running after V3FuncOpt and invoking runtime flush callbacks.
        // VL_WRITEF_NX calls the user-overridable VL_PRINTF. Block hot displays;
        // reload enclosing hoisted temporaries immediately after cold displays
        // (e.g. assertion failure messages).
        if (v3Global.opt.autoflush() || m_inWith || !inCold()) {
            m_canHoist = false;
            return;
        }
        {
            VL_RESTORER(m_inColdDisplay);
            m_inColdDisplay = true;
            const size_t seqBefore = m_seq;
            const size_t timesBefore = m_coldDisplayTimes;
            iterateChildrenConst(nodep);
            // A query in the arguments may be evaluated after a $time/$realtime there, which
            // may call the user's sc_time_stamp(), before any reload
            if (m_coldDisplayTimes != timesBefore && m_seq != seqBefore) m_canHoist = false;
        }
        if (!m_canHoist) return;
        recordColdBarrier(nodep);
    }
    void visit(AstStop* nodep) override {
        if (!m_canHoist) return;
        // VL_STOP_MT invokes flush callbacks and returns when fatalOnError(false),
        // errorLimit, or a custom vl_stop hook is active. Block hot stops; reload
        // enclosing hoisted temporaries immediately after cold stops.
        if (m_inWith || !inCold()) {
            m_canHoist = false;
            return;
        }
        recordColdBarrier(nodep);
    }
    void visit(AstCMethodHard* nodep) override {
        if (!m_canHoist) return;
        if (!nodep->isPure()) {
            m_canHoist = false;
            return;
        }
        iterateChildrenConst(nodep);
    }
    void visit(AstWith* nodep) override {
        if (!m_canHoist) return;
        VL_RESTORER(m_inWith);
        m_inWith = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstLoop* nodep) override {
        if (!m_canHoist) return;
        VL_RESTORER(m_orderUnknown);
        m_orderUnknown = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstExprStmt* nodep) override {
        if (!m_canHoist) return;
        VL_RESTORER(m_orderUnknown);
        m_orderUnknown = true;
        visitNode(nodep);
    }
    void visit(AstIf* nodep) override {
        if (!m_canHoist) return;
        iterateAndNextConstNull(nodep->condp());
        if (!m_canHoist) return;
        // V3Branch predicts after this pass; use the prediction it will give
        VBranchPred pred = nodep->branchPred();
        if (pred.unknown()) {
            const auto it = m_predictions.find(nodep);
            if (it != m_predictions.end()) pred = it->second;
        }
        if (nodep->thensp()) {
            VL_RESTORER(m_curScope);
            pushScope(nodep, false, pred.unlikely());
            iterateAndNextConstNull(nodep->thensp());
            m_scopes[m_curScope].end = m_scopes.size();
            if (!m_canHoist) return;
        }
        if (nodep->elsesp()) {
            VL_RESTORER(m_curScope);
            pushScope(nodep, true, pred.likely());
            iterateAndNextConstNull(nodep->elsesp());
            m_scopes[m_curScope].end = m_scopes.size();
        }
    }
    void visit(AstCExpr* nodep) override {
        if (!m_canHoist) return;
        if (!nodep->isPure()) {
            m_canHoist = false;
            return;
        }
        if (nodep->isAssertCtl()) recordExpr(nodep);
        iterateChildrenConst(nodep);
    }
    void visit(AstNode* nodep) override {
        if (!m_canHoist) return;
        visitNode(nodep);
    }
    // True if a value of the data type holds a bounded queue, possibly as an element or
    // member. Class handles are not followed: copying one does not copy the object.
    bool hasBoundedQueue(const AstNodeDType* dtypep) {
        if (!dtypep) return false;
        const auto pair = m_boundedQueueDTypes.emplace(dtypep, false);
        if (!pair.second) return pair.first->second;
        bool& foundr = pair.first->second;
        if (const AstQueueDType* const qdtp = VN_CAST(dtypep, QueueDType)) {
            foundr = qdtp->boundp() || hasBoundedQueue(qdtp->subDTypep());
        } else if (const AstNodeUOrStructDType* const sdtp = VN_CAST(dtypep, NodeUOrStructDType)) {
            for (const AstMemberDType* const mdtp : sdtp->memberspList()) {
                if (hasBoundedQueue(mdtp->subDTypep())) {
                    foundr = true;
                    break;
                }
            }
        } else {
            // Arrays, references, members, enums, etc.; subDType2p is an associative array's
            // key. AstClassRefDType has no subDTypep
            foundr = hasBoundedQueue(dtypep->subDTypep()) || hasBoundedQueue(dtypep->subDType2p());
        }
        return foundr;
    }
    void visitNode(AstNode* nodep) {
        // Bounded queue mutations call VlQueue::applyBound -> Verilated::queueBoundError
        // -> VL_WARN_MT -> Verilated::runFlushCallbacks(). A bounded queue may also be built
        // implicitly as an element or member of the node's value (e.g. a queue of bounded
        // queues assigned from a queue of unbounded queues).
        if (hasBoundedQueue(nodep->dtypep())) {
            m_canHoist = false;
            return;
        }
        iterateChildrenConst(nodep);
    }

    // CONSTRUCTORS
    FuncOptAssertCtlVisitor(AstCFunc* funcp, const V3InstrCount::Predictions& predictions)
        : m_predictions{predictions} {
        m_scopes.push_back(Scope{funcp, false, 0, 0, 0});
        iterateAndNextConstNull(funcp->stmtsp());
        m_scopes[0].end = m_scopes.size();
    }

public:
    static void apply(FuncOptStats& stats, AstCFunc* funcp) {
        if (funcp->isCoroutine() || !funcp->stmtsp()) return;
        // Skip the branch prediction pass unless hoisting is possible
        if (!FuncOptAssertCtlScreenVisitor{funcp}.mayHoist()) return;
        V3InstrCount::Predictions predictions;
        V3InstrCount::count(funcp, predictions);
        FuncOptAssertCtlVisitor visitor{funcp, predictions};
        if (!visitor.m_canHoist) return;

        VNDeleter deleter;
        std::vector<std::pair<size_t, AstAssign*>> scopeInits;  // Scope -> temp loads
        size_t hoistIdx = 0;
        for (const ExprGroup& group : visitor.m_groups) {
            if (group.exprps.size() < 2 || group.hasColdHoist) continue;
            AstCExpr* const firstp = group.exprps.front();
            FileLine* const flp = firstp->fileline();
            AstVar* const varp
                = new AstVar{flp, VVarType::BLOCKTEMP,
                             "__VassertCtl_" + std::to_string(hoistIdx++), firstp->dtypep()};
            varp->funcLocal(true);
            varp->noReset(true);
            funcp->addVarsp(varp);

            firstp->replaceWith(new AstVarRef{flp, varp, VAccess::READ});
            AstAssign* const assignp
                = new AstAssign{flp, new AstVarRef{flp, varp, VAccess::WRITE}, firstp};

            bool merged = false;
            for (auto& entry : scopeInits) {
                if (entry.first == group.lca) {
                    entry.second = AstNode::addNext(entry.second, assignp);
                    merged = true;
                    break;
                }
            }
            if (!merged) scopeInits.emplace_back(group.lca, assignp);

            // O(1) per group and barrier; groups are bounded by the distinct query kinds
            const size_t lcaEnd = visitor.m_scopes[group.lca].end;
            for (const ColdBarrier& barrier : visitor.m_coldBarriers) {
                // No reload if no use of the temp may execute after the barrier
                if (!barrier.orderUnknown && barrier.seq > group.lastSeq) continue;
                if (group.lca <= barrier.scope && barrier.scope < lcaEnd) {
                    AstNodeStmt* const barrierp = barrier.lastp;
                    FileLine* const barrierFlp = barrierp->fileline();
                    AstAssign* const reloadp = new AstAssign{
                        barrierFlp, new AstVarRef{barrierFlp, varp, VAccess::WRITE},
                        firstp->cloneTreePure(false)};
                    barrierp->addNextHere(reloadp);
                    ++stats.m_assertCtlReloads;
                }
            }

            for (size_t i = 1; i < group.exprps.size(); ++i) {
                AstCExpr* const exprp = group.exprps[i];
                exprp->replaceWith(new AstVarRef{exprp->fileline(), varp, VAccess::READ});
                VL_DO_DANGLING(deleter.pushDeletep(exprp), exprp);
            }
            stats.m_assertCtlEliminated += group.exprps.size() - 1;
        }
        for (const auto& entry : scopeInits) {
            const Scope& scope = visitor.m_scopes[entry.first];
            if (scope.ownerp == funcp) {
                funcp->prependStmtsp(entry.second);
            } else {
                AstIf* const ifp = VN_AS(scope.ownerp, If);
                AstNode* const headp = scope.isElse ? ifp->elsesp() : ifp->thensp();
                UASSERT_OBJ(headp, ifp, "LCA AstIf branch must be non-empty");
                headp->addHereThisAsNext(entry.second);
            }
        }
    }
};

//######################################################################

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
                    if (v3Global.opt.fFuncSplitCat() || v3Global.opt.fFuncBalanceCat()) {
                        FuncOptVisitor::apply(stats, cfuncp);
                    }
                    if (v3Global.opt.fFuncAssertCtl()) {
                        FuncOptAssertCtlVisitor::apply(stats, cfuncp);
                    }
                }
            }
        }
    }
    V3Global::dumpCheckGlobalTree("funcopt", 0, dumpTreeEitherLevel() >= 3);
}
