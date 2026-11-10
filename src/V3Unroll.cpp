// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Loop unrolling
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
// Unroll AstLoopStmts
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Unroll.h"

#include "V3Const.h"
#include "V3Stats.h"

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Statistics tracking

struct UnrollStats final {
    class Stat final {
        size_t m_value = 0;  // Statistics value
        const char* const m_name;  // Name for stats file and UDEBUG

    public:
        explicit Stat(const char* const name)
            : m_name{name} {}
        ~Stat() { V3Stats::addStat("Optimizations, Loop unrolling, "s + m_name, m_value); }
        const char* name() const { return m_name; }
        Stat& operator++() {
            ++m_value;
            return *this;
        }
        Stat& operator+=(size_t v) {
            m_value += v;
            return *this;
        }
    };

    // STATE - statistics
    Stat m_nFailCall{"Failed - non-inlined call"};
    Stat m_nFailCondition{"Failed - unknown loop condition"};
    Stat m_nFailFork{"Failed - contains fork"};
    Stat m_nFailNestedLoopTest{"Failed - loop test in sub-statement"};
    Stat m_nFailTimingControl{"Failed - contains timing control"};
    Stat m_nFailUnrollCount{"Failed - reached --unroll-count"};
    Stat m_nFailUnrollStmts{"Failed - reached --unroll-stmts"};
    Stat m_nPragmaDisabled{"Pragma unroll_disable"};
    Stat m_nUnrolledLoops{"Unrolled loops"};
    Stat m_nUnrolledIters{"Unrolled iterations"};
    Stat m_bitScanLowered{"Lowered priority-encoder to mostsetbitp1"};
    Stat m_countOnesLowered{"Lowered count-set-bits to countones"};
};

//######################################################################
// Variable bindings
class UnrolllBindings final {
    // NODE STATE
    // AstVarScope::user1()    int: index of the binding in m_bindings
    const VNUser1InUse m_inuser1;

    // STATE
    // Map from AstVarScope::user1() to current variable value, nullptr if not bound - idx 0 unused
    std::vector<AstConst*> m_curr{nullptr};
    // Map from AstVarScope::user1() to its AstVar* (for invalidating all instances of a member)
    std::vector<const AstVar*> m_vars{nullptr};
    // Stack of binding checkpoints
    std::vector<std::vector<AstConst*>> m_checkpoints;

public:
    // CONSTRUCTOR
    UnrolllBindings() = default;
    ~UnrolllBindings() = default;
    VL_UNCOPYABLE(UnrolllBindings);
    VL_UNMOVABLE(UnrolllBindings);

    // METHODS
    void clear() {
        m_curr.resize(1);
        m_vars.resize(1);
        m_checkpoints.clear();
        AstNode::user1ClearTree();
    }

    void checkpoint() { m_checkpoints.push_back(m_curr); }

    void revert() {
        m_curr = std::move(m_checkpoints.back());
        m_checkpoints.pop_back();
    }

    void commit() { m_checkpoints.pop_back(); }

    void set(AstVarScope* vscp, AstConst* valp) {
        if (!vscp->user1()) {
            vscp->user1(m_vars.size());
            m_vars.push_back(vscp->varp());
        }
        const size_t idx = vscp->user1();
        if (idx >= m_curr.size()) m_curr.resize(idx + 1, nullptr);
        UINFO(6, "Binding SET " << vscp->name() << " / " << idx << " := " << valp);
        m_curr[idx] = valp;
    }

    void invalidateVar(const AstVar* varp) {
        for (size_t i = 1; i < m_curr.size(); ++i) {
            if (m_vars[i] == varp) m_curr[i] = nullptr;
        }
    }

    AstConst* get(AstVarScope* vscp) {
        // It's possible after a revert that user1 is set, but the vector is shorter, pad up
        if (static_cast<size_t>(vscp->user1()) >= m_curr.size()) {
            m_curr.resize(vscp->user1() + 1, nullptr);
        }
        AstConst* const valp = vscp->user1() ? m_curr[vscp->user1()] : nullptr;
        UINFO(6, "Binding GET " << vscp->name() << " / " << vscp->user1() << " == " << valp);
        return valp;
    }
};

//######################################################################
// Counted loop patterns

// Peel value-preserving width casts (Extend/ExtendS, or a low-bits Sel with lsb 0) to the
// underlying VarRef.  A Sel kept narrower than 'minWidth' is a lossy narrowing (idx[1:0])
// and is rejected.
static AstVarRef* unwrapToVarRef(AstNodeExpr* nodep, int minWidth) {
    while (true) {
        if (AstVarRef* const refp = VN_CAST(nodep, VarRef)) return refp;
        if (AstExtend* const ep = VN_CAST(nodep, Extend)) {
            nodep = ep->lhsp();
        } else if (AstExtendS* const ep = VN_CAST(nodep, ExtendS)) {
            nodep = ep->lhsp();
        } else if (AstSel* const sp = VN_CAST(nodep, Sel)) {
            const AstConst* const lsbp = VN_CAST(sp->lsbp(), Const);
            if (!lsbp || lsbp->toUInt() != 0 || sp->width() < minWidth) return nullptr;
            nodep = sp->fromp();
        } else {
            return nullptr;
        }
    }
}
// True if 'nodep' is exactly '1 + var' for 'vscp' (V3Const puts the constant on the LHS).
// Passing the add's width as minWidth rejects a lossy increment like 32'(i[1:0]) + 1.
static bool isVarPlus1(AstNode* nodep, const AstVarScope* vscp) {
    AstAdd* const addp = VN_CAST(nodep, Add);
    if (!addp || !addp->lhsp()->isOne()) return false;
    const AstVarRef* const rp = unwrapToVarRef(addp->rhsp(), addp->width());
    return rp && rp->varScopep() == vscp;
}
// Match a strict ascending loop bound 'idx < W'.  V3Const canonicalizes this to the
// 'W > idx' form (Gt unsigned, GtS signed), so only that form is matched.
static bool ascendingBound(AstNodeExpr* condp, AstConst*& wp, AstVarRef*& idxRefp) {
    if (!VN_IS(condp, Gt) && !VN_IS(condp, GtS)) return false;
    AstNodeBiop* const bp = VN_AS(condp, NodeBiop);
    wp = VN_CAST(bp->lhsp(), Const);
    idxRefp = VN_CAST(bp->rhsp(), VarRef);
    return wp && idxRefp && !wp->num().isFourState();
}

//######################################################################
// Unroll one AstLoop

class UnrollOneVisitor final : VNVisitor {
    // TYPES
    enum class State : uint8_t {
        UNROLL,  // Unrolling in progress
        TERMINATED,  // Loop terminated, unrolling successful
        FAILED  // Gave up unrolling
    };

    // STATE
    UnrollStats& m_stats;  // Statistics tracking
    UnrolllBindings& m_bindings;  // Variable bindings
    AstLoop* const m_loopp;  // The loop we are trying to unroll
    AstNode* m_stmtsp = nullptr;  // Resulting unrolled statements
    size_t m_unrolledSize = 0;  // Number of nodes in unrolled loop
    const bool m_unrollFull = m_loopp->unroll().isSetTrue();  // Completely unroll the loop?
    State m_state = State::UNROLL;  // Unrolling state

    // METHODS
    void cantUnroll(AstNode* nodep, UnrollStats::Stat& stat) {
        m_state = State::FAILED;
        ++stat;
        UINFO(4, "   Can't Unroll: " << stat.name() << " :" << nodep);
    }

    // Add processed statements to the unrolled result
    void emit(AstNode* stmtsp) {
        m_stmtsp = AstNode::addNextNull(m_stmtsp, stmtsp);
        if (m_state == State::FAILED) return;
        for (const AstNode* const stmtp : VNList<AstNode>{stmtsp}) {
            UASSERT_OBJ(m_state != State::TERMINATED, stmtp, "Statements after JumpGo");
            // A JumpGo always redirects to the end of an enclosing JumpBlock, so it must go
            // outside the loop. The loop terminates.
            if (VN_IS(stmtp, JumpGo)) m_state = State::TERMINATED;
            // Check if we reached the size limit, unless full unrolling is requested
            if (!m_unrollFull) {
                m_unrolledSize += stmtp->nodeCount();
                if (m_unrolledSize > static_cast<size_t>(v3Global.opt.unrollStmts())) {
                    cantUnroll(m_loopp, m_stats.m_nFailUnrollStmts);
                    return;
                }
            }
        }
    }

    // Returns false if the loop terminated (or we gave up)
    bool unrollOneIteration(AstNode* stmtsp) {
        // Process one body statement at a time
        for (AstNode* const stmtp : VNList<AstNode>{stmtsp}) {
            // Clone and process one body statement, the visitors 'emit' the results
            iterate(stmtp->cloneTree(false));
            if (m_state != State::UNROLL) return false;
        }
        // One iteration done, loop continues
        return true;
    }

    // True if the loop is 'while (C > i) { ...; i = i + 1; }' with 'i' bound, and the condition
    // holds for its first 'limit + 1' values, with no other write to 'i' and no jump in the body
    bool exceedsLimit(size_t limit) {
        AstLoopTest* const testp = VN_CAST(m_loopp->stmtsp(), LoopTest);
        if (!testp) return false;
        AstAssign* const incp = VN_CAST(m_loopp->stmtsp()->lastp(), Assign);
        AstConst* boundp = nullptr;
        AstVarRef* refp = nullptr;
        if (!incp || !ascendingBound(testp->condp(), boundp, refp)) return false;
        AstVarScope* const vscp = refp->varScopep();
        const AstVarRef* const lhsp = VN_CAST(incp->lhsp(), VarRef);
        if (!lhsp || lhsp->varScopep() != vscp || !isVarPlus1(incp->rhsp(), vscp)) return false;
        const AstConst* const initp = m_bindings.get(vscp);
        if (!initp) return false;
        V3Number value{initp->num()};
        const V3Number one{&value, value.width(), 1};
        V3Number cond{&value};
        V3Number next{&value, value.width()};
        for (size_t i = 0; i <= limit; ++i) {
            VN_AS(testp->condp(), NodeBiop)->numberOperate(cond, boundp->num(), value);
            if (!cond.isTrue()) return false;
            next.opAdd(value, one);
            value = next;
        }
        return !m_loopp->exists([&](const AstNode* nodep) {
            if (VN_IS(nodep, JumpGo)) return true;
            const AstVarRef* const varRefp = VN_CAST(nodep, VarRef);
            if (!varRefp || varRefp == lhsp || !varRefp->access().isWriteOrRW()) return false;
            return varRefp->varScopep() == vscp || varRefp->varp()->vifProxyForp() == vscp->varp();
        });
    }

    // Substitute all reads of bound variables with their value. If a write is
    // encountered, remove the binding and don't substitute that variable.
    // Returns false if we can't unroll
    bool process(AstNode* nodep) {
        UASSERT_OBJ(m_state == State::UNROLL, nodep, "Unrolling already stopped");
        if (!nodep) return true;
        // Variable references we should try to substitute
        std::vector<AstVarRef*> toSubstitute;
        // Walk subtree, keeping AstHidden references intact while invalidating hidden writes
        class ProcessVisitor final : public VNVisitor {
            UnrollOneVisitor& m_outer;
            std::vector<AstVarRef*>& m_toSubstitute;
            void visit(AstHidden* np) override {
                if (m_outer.m_state == State::FAILED) return;
                iterateAndNextNull(np->stmtsp());
                for (const AstVarRef* const refp : np->wrspList()) {
                    const AstVar* const memberp = refp->varp()->vifProxyForp();
                    UASSERT_OBJ(memberp, refp, "Expected virtual interface proxy");
                    m_outer.m_bindings.invalidateVar(memberp);
                }
            }
            void visit(AstLoopTest* np) override {
                if (m_outer.m_state == State::FAILED) return;
                // Nested loop is OK, bail only if the nested LoopTest is for the current loop
                if (np->loopp() == m_outer.m_loopp) {
                    m_outer.cantUnroll(np, m_outer.m_stats.m_nFailNestedLoopTest);
                    return;
                }
                iterateChildren(np);
            }
            void visit(AstFork* np) override {
                if (m_outer.m_state == State::FAILED) return;
                m_outer.cantUnroll(np, m_outer.m_stats.m_nFailFork);
            }
            void visit(AstNodeCCall* np) override {
                if (m_outer.m_state == State::FAILED) return;
                if (!np->isPure()) {
                    m_outer.cantUnroll(np, m_outer.m_stats.m_nFailCall);
                    return;
                }
                iterateChildren(np);
            }
            void visit(AstVarRef* np) override {
                if (m_outer.m_state == State::FAILED) return;
                AstConst* const valp = m_outer.m_bindings.get(np->varScopep());
                if (!valp) return;
                if (np->access().isWriteOrRW()) {
                    m_outer.m_bindings.set(np->varScopep(), nullptr);
                    return;
                }
                m_toSubstitute.push_back(np);
            }
            void visit(AstNode* np) override {
                if (m_outer.m_state == State::FAILED) return;
                if (np->isTimingControl()) {
                    m_outer.cantUnroll(np, m_outer.m_stats.m_nFailTimingControl);
                    return;
                }
                iterateChildren(np);
            }

        public:
            ProcessVisitor(UnrollOneVisitor& outer, std::vector<AstVarRef*>& toSub, AstNode* np)
                : m_outer{outer}
                , m_toSubstitute{toSub} {
                iterate(np);
            }
        };
        ProcessVisitor{*this, toSubstitute, nodep};
        // Give up if we have to
        if (m_state == State::FAILED) return false;
        // Actually substitute the variables that still have bindings
        for (AstVarRef* const refp : toSubstitute) {
            // Pick up bound value
            AstConst* const valp = m_bindings.get(refp->varScopep());
            // Binding might have been removed after adding to 'toSubstitute'
            if (!valp) continue;
            // Substitute it
            refp->replaceWith(valp->cloneTree(false));
            VL_DO_DANGLING(pushDeletep(refp), refp);
        }
        return true;
    }

    // CONSTRUCTOR
    UnrollOneVisitor(UnrollStats& stats, UnrolllBindings& bindings, AstLoop* loopp)
        : m_stats{stats}
        , m_bindings{bindings}
        , m_loopp{loopp} {
        UASSERT_OBJ(!loopp->contsp(), loopp, "'contsp' only used before LinkJump");
        // Do not unroll if we are told not to
        if (loopp->unroll().isSetFalse()) {
            cantUnroll(loopp, m_stats.m_nPragmaDisabled);
            return;
        }
        // Attempt to unroll the loop
        const size_t iterLimit = m_unrollFull ? v3Global.opt.unrollLimit()  //
                                              : v3Global.opt.unrollCount();
        size_t iterCount = 0;
        // If the loop is sure to reach the limit, fail without building its iterations
        if (!m_unrollFull && exceedsLimit(iterLimit)) iterCount = iterLimit + 1;
        do {
            if (iterCount > iterLimit) {
                cantUnroll(m_loopp, m_stats.m_nFailUnrollCount);
                if (m_unrollFull) {
                    loopp->v3error("Unrolling procedural loop with '/* verilator unroll_full */' "
                                   "took too long; probably this is an infinite loop, otherwise "
                                   "set '--unroll-limit' above "
                                   << iterLimit);
                }
                return;
            }
            ++iterCount;
        } while (unrollOneIteration(loopp->stmtsp()));

        if (m_state == State::TERMINATED) {
            ++m_stats.m_nUnrolledLoops;
            m_stats.m_nUnrolledIters += iterCount;
        }
    }

    // VISIT - these are called for each detached body statement, only while 'm_state' is
    // UNROLL. They must either 'emit' the processed statement, or delete it.
    void visit(AstNode* nodep) override {
        // Generic body statement, just substitute
        process(nodep);
        emit(nodep);
    }
    void visit(AstLoopTest* nodep) override {
        // Substitute the condition only, this is not a nested AstLoopTest
        if (process(nodep->condp())) {
            AstNode* const condp = V3Const::constifyEdit(nodep->condp());
            if (condp->isZero()) {
                // Loop terminates
                m_state = State::TERMINATED;
            } else if (condp->isTrue()) {
                // Loop continues
            } else {
                // Loop condition unknown - cannot unroll
                cantUnroll(condp, m_stats.m_nFailCondition);
            }
        }
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }
    void visit(AstAssign* nodep) override {
        // Can't do it if delayed
        if (nodep->timingControlp()) {
            cantUnroll(nodep, m_stats.m_nFailTimingControl);
        } else if (process(nodep->rhsp())) {
            // If a simple variable assignment, update the binding
            AstVarRef* const lhsp = VN_CAST(nodep->lhsp(), VarRef);
            AstConst* const valp = VN_CAST(V3Const::constifyEdit(nodep->rhsp()), Const);
            if (lhsp && valp && !lhsp->varp()->isForced() && !lhsp->varp()->isSigUserRWPublic()) {
                m_bindings.set(lhsp->varScopep(), valp);
            } else if (process(nodep->lhsp())) {
                // Fold the substituted index of a selected bit range
                if (AstSel* const selp = VN_CAST(nodep->lhsp(), Sel)) {
                    V3Const::constifyEdit(selp->lsbp());
                }
            }
        }
        emit(nodep);
    }
    void visit(AstIf* nodep) override {
        if (process(nodep->condp())) {
            // If condition is constant, process the statements of the relevant branch instead
            if (AstConst* const condp = VN_CAST(V3Const::constifyEdit(nodep->condp()), Const)) {
                AstNode* stmtp = condp->isTrue() ? nodep->thensp() : nodep->elsesp();
                while (stmtp && m_state == State::UNROLL) {
                    AstNode* const nextp = stmtp->nextp();
                    iterate(stmtp->unlinkFrBack());
                    stmtp = nextp;
                }
                // Any remaining statements are dead, or gave up
                VL_DO_DANGLING(pushDeletep(nodep), nodep);
                return;
            }
            // Otherwise just like a generic statement
            process(nodep);
        }
        emit(nodep);
    }
    void visit(AstLoop* nodep) override {
        m_bindings.checkpoint();
        std::pair<AstNode*, bool> pair = UnrollOneVisitor::apply(m_stats, m_bindings, nodep);

        // If failed, revert the bindings and process the loop as a generic statement
        if (!pair.second) {
            m_bindings.revert();
            process(nodep);
            emit(nodep);
            return;
        }

        // Commit the bindings and replace the loop with the unrolled code
        m_bindings.commit();
        emit(pair.first);
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }

public:
    // Unroll the given loop. Returns the resulting statements and a flag indicating success
    static std::pair<AstNode*, bool> apply(UnrollStats& stats, UnrolllBindings& bindings,
                                           AstLoop* loopp) {
        UnrollOneVisitor visitor{stats, bindings, loopp};
        // If successfully unrolled, return the resulting list of statements - might be empty
        if (visitor.m_state == State::TERMINATED) return {visitor.m_stmtsp, true};
        // Otherwise delete intermediate results
        if (visitor.m_stmtsp) VL_DO_DANGLING(visitor.m_stmtsp->deleteTree(), visitor.m_stmtsp);
        return {nullptr, false};
    }
};

//######################################################################
// Unroll all AstLoop statements

class UnrollAllVisitor final : VNVisitor {
    // STATE
    UnrollStats m_stats;  // Statistic tracking
    UnrolllBindings m_bindings;  // Variable bindings

    // METHODS
    // Resize the 32-bit reduction to the accumulator width; truncating the low bits matches
    // the original counted loop's wrap-around.
    static AstNodeExpr* resizeToWidth(AstNodeExpr* exprp, const AstVarRef* targetRefp) {
        const int width = targetRefp->width();
        if (width == 32) return exprp;
        FileLine* const flp = exprp->fileline();
        if (width < 32) return new AstSel{flp, exprp, 0, width};
        AstExtend* const extp = new AstExtend{flp, exprp};
        extp->dtypeFrom(targetRefp);
        return extp;
    }
    // Recognize the redundant in-range guard Verilator auto-inserts for a select into a
    // non-power-of-two vector.  V3Const canonicalizes 'idx <= C' to '(C >= idx)' (Gte/GteS,
    // const on the LHS), so only that form occurs; with C >= W-1 it is always true for idx
    // in 0..W-1.
    static bool isInRangeGuard(AstNodeExpr* condp, const AstVarScope* idxVscp, uint32_t width,
                               int addrBits) {
        if (!VN_IS(condp, Gte) && !VN_IS(condp, GteS)) return false;
        AstNodeBiop* const bp = VN_AS(condp, NodeBiop);
        const AstConst* const cp = VN_CAST(bp->lhsp(), Const);
        if (!cp || cp->num().isFourState() || cp->toUInt() < width - 1) return false;
        const AstVarRef* const rp = unwrapToVarRef(bp->rhsp(), addrBits);
        return rp && rp->varScopep() == idxVscp;
    }
    // Recognize a single-bit scan loop over all W bits of 'vec' (idx 0..W-1, target
    // pre-zeroed) and lower it to a bit-reduction primitive.  Two idioms are matched:
    //   target = 0; idx = 0;
    //   loop { looptest(W > idx); if (...vec[idx]...) target = <e>; idx = idx + 1; }
    // where, when W == width(vec):
    //   <e> = idx + 1     => target = $mostsetbitp1(vec)  (leading-one / bit-width)
    //   <e> = target + 1  => target = $countones(vec)     (population count)
    bool tryLowerBitScanLoop(AstLoop* loopp) {
        AstLoopTest* const testp = VN_CAST(loopp->stmtsp(), LoopTest);
        if (!testp) return false;
        AstIf* const ifp = VN_CAST(testp->nextp(), If);
        if (!ifp) return false;
        AstAssign* const incp = VN_CAST(ifp->nextp(), Assign);
        if (!incp || incp->nextp()) return false;
        AstConst* wp = nullptr;
        AstVarRef* idxRefp = nullptr;
        if (!ascendingBound(testp->condp(), wp, idxRefp)) return false;
        AstVarScope* const idxVscp = idxRefp->varScopep();
        const uint32_t width = wp->toUInt();
        // Bits needed to address all W bits of 'vec' (clog2(W)); a narrower index is lossy.
        const int addrBits = width <= 1 ? 1 : V3Number::log2b(width - 1) + 1;
        const AstConst* const idxInitp = m_bindings.get(idxVscp);
        if (!idxInitp || !idxInitp->isZero()) return false;
        AstVarRef* const incLhsp = VN_CAST(incp->lhsp(), VarRef);
        if (!incLhsp || incLhsp->varScopep() != idxVscp) return false;
        if (!isVarPlus1(incp->rhsp(), idxVscp)) return false;
        if (ifp->elsesp()) return false;
        AstAssign* const thenp = VN_CAST(ifp->thensp(), Assign);
        if (!thenp || thenp->nextp()) return false;
        AstVarRef* const targetRefp = VN_CAST(thenp->lhsp(), VarRef);
        if (!targetRefp) return false;
        AstVarScope* const targetVscp = targetRefp->varScopep();
        if (targetVscp == idxVscp) return false;
        const bool isLeadingOne = isVarPlus1(thenp->rhsp(), idxVscp);
        const bool isCountOnes = !isLeadingOne && isVarPlus1(thenp->rhsp(), targetVscp);
        if (!isLeadingOne && !isCountOnes) return false;
        // If-cond is the 1-bit select 'vec[idx]', possibly wrapped in the redundant in-range
        // guard Verilator auto-inserts (as 'guard && sel') for a non-power-of-two vector:
        //   '(idx <= W-1) && vec[idx]'        (default / --x-assign 0; a LogAnd), or
        //   '(idx <= W-1) ? vec[idx] : <x>'   (--x-assign unique; a Cond).
        // The guard is always true for idx in 0..W-1, so peel it to reach the select.  Any
        // other compound condition (e.g. 'vec[idx] && en') leaves a non-select, rejected below.
        AstNodeExpr* condp = ifp->condp();
        if (AstLogAnd* const andp = VN_CAST(condp, LogAnd)) {
            if (isInRangeGuard(andp->lhsp(), idxVscp, width, addrBits)) condp = andp->rhsp();
        } else if (AstCond* const ternp = VN_CAST(condp, Cond)) {
            if (isInRangeGuard(ternp->condp(), idxVscp, width, addrBits)) condp = ternp->thenp();
        }
        AstSel* const selp = VN_CAST(condp, Sel);
        if (!selp || selp->width() != 1) return false;
        const AstVarRef* const fromp = VN_CAST(selp->fromp(), VarRef);
        if (!fromp) return false;
        const AstVarScope* const fromVscp = fromp->varScopep();
        if (fromVscp == idxVscp || fromVscp == targetVscp) return false;
        AstNodeExpr* const vecExprp = selp->fromp();
        // Must scan all W bits of 'vec', indexed by exactly 'idx' (address kept >= clog2(W),
        // so a lossy narrowing like vec[idx[2:0]] is rejected).
        if (static_cast<int>(width) != vecExprp->width()) return false;
        const AstVarRef* const idxInSelp = unwrapToVarRef(selp->lsbp(), addrBits);
        if (!idxInSelp || idxInSelp->varScopep() != idxVscp) return false;
        // 'target' must be const-0 immediately before the loop (collected in m_bindings),
        // so that an all-zero 'vec' yields 0, matching $mostsetbitp1's definition.
        const AstConst* const targetInitp = m_bindings.get(targetVscp);
        if (!targetInitp || !targetInitp->isZero()) return false;
        // Rewrite to 'target = <reduction>(vec); idx = W'.  The 'idx = W' store preserves the
        // loop's exit value, so this is sound even if idx is read afterwards (else DCE drops it).
        FileLine* const flp = loopp->fileline();
        AstNodeExpr* reducep;
        if (isLeadingOne) {
            reducep = new AstMostSetBitP1{flp, vecExprp->cloneTree(false)};
        } else {
            AstCountOnes* const conep = new AstCountOnes{flp, vecExprp->cloneTree(false)};
            reducep = conep;
        }
        reducep = resizeToWidth(reducep, targetRefp);
        AstAssign* const newp = new AstAssign{flp, targetRefp->cloneTree(false), reducep};
        newp->addNext(new AstAssign{flp, incLhsp->cloneTree(false), wp->cloneTree(false)});
        loopp->replaceWith(newp);
        VL_DO_DANGLING(pushDeletep(loopp), loopp);
        if (isLeadingOne) {
            UINFO(4, "Lowered priority-encoder loop to $mostsetbitp1: " << newp);
            ++m_stats.m_bitScanLowered;
        } else {
            UINFO(4, "Lowered count-set-bits loop to $countones: " << newp);
            ++m_stats.m_countOnesLowered;
        }
        return true;
    }

    // VISIT
    void visit(AstLoop* nodep) override {
        // Gather variable bindings from the preceding statements
        m_bindings.clear();
        for (AstNode *succp = nodep, *currp = nodep->backp(); true;
             succp = currp, currp = currp->backp()) {
            // If the current statement is in higher list, proceed carefully
            if (currp->nextp() != succp) {
                // Jump block is OK, there is only one way to get here
                if (VN_IS(currp, JumpBlock)) continue;
                // TODO: if?
                // Otherwise we dont' know the control flow, give up
                break;
            }
            AstAssign* const assignp = VN_CAST(currp, Assign);
            if (!assignp) break;
            AstConst* const valp = VN_CAST(V3Const::constifyEdit(assignp->rhsp()), Const);
            if (!valp) break;
            AstVarRef* const lhsp = VN_CAST(assignp->lhsp(), VarRef);
            if (!lhsp) break;
            // Don't bind if volatile
            if (lhsp->varp()->isForced() || lhsp->varp()->isSigUserRWPublic()) continue;
            // Don't overwrite a later binding
            if (m_bindings.get(lhsp->varScopep())) continue;
            // Set up the binding
            m_bindings.set(lhsp->varScopep(), valp);
        }

        // Recognize a bit counting loop and lower it to a builtin
        if (v3Global.opt.fBitScanLoops() && tryLowerBitScanLoop(nodep)) return;

        // Attempt to unroll this loop
        const std::pair<AstNode*, bool> pair = UnrollOneVisitor::apply(m_stats, m_bindings, nodep);

        // If failed, carry on with nested loop
        if (!pair.second) {
            iterateChildren(nodep);
            return;
        }

        // Otherwise replace the loop with the unrolled code - might be empty
        if (pair.first) {
            nodep->replaceWith(pair.first);
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
        } else {
            VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
        }
        // Iteration continues with the unrolled body
    }
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

    // CONSTRUCTOR
    explicit UnrollAllVisitor(AstNetlist* netlistp) { iterate(netlistp); }

public:
    static void apply(AstNetlist* netlistp) { UnrollAllVisitor{netlistp}; }
};

//######################################################################
// V3Unroll class functions

void V3Unroll::unrollAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    UnrollAllVisitor::apply(nodep);
    V3Global::dumpCheckGlobalTree("unroll", 0, dumpTreeEitherLevel() >= 3);
}
