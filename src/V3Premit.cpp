// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Add temporaries, such as for premit nodes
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
// V3Premit's Transformations:
//
// Each module:
//      For each wide OP, make a a temporary variable with the wide value
//      For each deep expression, assign expression to temporary.
//
// Each display (independent transformation; here as Premit is a good point)
//      If autoflush, insert a flush
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Premit.h"

#include "V3ConstPool.h"
#include "V3Stats.h"
#include "V3UniqueNames.h"

VL_DEFINE_DEBUG_FUNCTIONS;

constexpr int STATIC_CONST_MIN_WIDTH = 256;  // Minimum size to extract to static constant

//######################################################################
// Sink std::string locals into the deepest enclosing conditional block

class SinkLocalStringsVisitor final : public VNVisitorConst {
    // NODE STATE
    //  AstVar::user2()         -> unsigned: 1-based index into m_candidates (0 = not candidate)
    const VNUser2InUse m_inuser2;

    static constexpr size_t UNSET_SCOPE = std::numeric_limits<size_t>::max();

    struct SinkScope final {
        AstNode* nodep = nullptr;  // AstCFunc (root), AstIf, AstCLocalScope, or AstJumpBlock
        bool isElse = false;  // When nodep is AstIf: false = thensp, true = elsesp
        size_t parent = 0;  // Parent index in m_scopes
        size_t depth = 0;  // Depth from root (0 for AstCFunc)
        AstCLocalScope* lscopep = nullptr;  // Existing or lazily created AstCLocalScope
    };

    std::vector<AstVar*> m_candidates;
    std::vector<size_t> m_lca;
    std::vector<SinkScope> m_scopes;
    size_t m_curScope = 0;
    bool m_allowSink = true;
    bool m_hasUserC = false;

    size_t pushScope(AstNode* nodep, bool isElse, AstCLocalScope* lscopep = nullptr) {
        const size_t idx = m_scopes.size();
        m_scopes.push_back(
            SinkScope{nodep, isElse, m_curScope, m_scopes[m_curScope].depth + 1, lscopep});
        return idx;
    }

    size_t computeLca(size_t a, size_t b) const {
        while (m_scopes[a].depth > m_scopes[b].depth) a = m_scopes[a].parent;
        while (m_scopes[b].depth > m_scopes[a].depth) b = m_scopes[b].parent;
        while (a != b) {
            a = m_scopes[a].parent;
            b = m_scopes[b].parent;
        }
        return a;
    }

    AstCLocalScope* getOrCreateLocalScope(SinkScope& target) {
        if (target.lscopep) return target.lscopep;
        if (AstIf* const ifp = VN_CAST(target.nodep, If)) {
            AstNodeStmt* const firstp = target.isElse ? ifp->elsesp() : ifp->thensp();
            UASSERT_OBJ(firstp, ifp, "Empty AstIf branch cannot hold sunk variable");
            if (!firstp->nextp() && VN_IS(firstp, CLocalScope)) {
                target.lscopep = VN_AS(firstp, CLocalScope);
            } else {
                AstNodeStmt* const stmtsp = firstp->unlinkFrBackWithNext();
                target.lscopep = new AstCLocalScope{ifp->fileline(), stmtsp};
                if (target.isElse) {
                    ifp->addElsesp(target.lscopep);
                } else {
                    ifp->addThensp(target.lscopep);
                }
            }
            return target.lscopep;
        }
        if (AstJumpBlock* const jbp = VN_CAST(target.nodep, JumpBlock)) {
            AstNodeStmt* const firstp = jbp->stmtsp();
            UASSERT_OBJ(firstp, jbp, "Empty AstJumpBlock cannot hold sunk variable");
            if (!firstp->nextp() && VN_IS(firstp, CLocalScope)) {
                target.lscopep = VN_AS(firstp, CLocalScope);
            } else {
                AstNodeStmt* const stmtsp = firstp->unlinkFrBackWithNext();
                target.lscopep = new AstCLocalScope{jbp->fileline(), stmtsp};
                jbp->addStmtsp(target.lscopep);
            }
            return target.lscopep;
        }
        target.nodep->v3fatalSrc("Unexpected sink target node");
        return nullptr;
    }

    // VISITORS
    void visit(AstIf* nodep) override {
        iterateAndNextConstNull(nodep->condp());
        if (nodep->thensp()) {
            if (m_allowSink) {
                VL_RESTORER(m_curScope);
                m_curScope = pushScope(nodep, false);
                iterateAndNextConstNull(nodep->thensp());
            } else {
                iterateAndNextConstNull(nodep->thensp());
            }
        }
        if (nodep->elsesp()) {
            if (m_allowSink) {
                VL_RESTORER(m_curScope);
                m_curScope = pushScope(nodep, true);
                iterateAndNextConstNull(nodep->elsesp());
            } else {
                iterateAndNextConstNull(nodep->elsesp());
            }
        }
    }
    void visit(AstCLocalScope* nodep) override {
        iterateAndNextConstNull(nodep->varsp());
        if (nodep->stmtsp()) {
            if (m_allowSink) {
                VL_RESTORER(m_curScope);
                m_curScope = pushScope(nodep, false, nodep);
                iterateAndNextConstNull(nodep->stmtsp());
            } else {
                iterateAndNextConstNull(nodep->stmtsp());
            }
        }
    }
    void visit(AstJumpBlock* nodep) override {
        if (nodep->stmtsp()) {
            if (m_allowSink) {
                VL_RESTORER(m_curScope);
                m_curScope = pushScope(nodep, false);
                iterateAndNextConstNull(nodep->stmtsp());
            } else {
                iterateAndNextConstNull(nodep->stmtsp());
            }
        }
    }
    // Never sink std::string locals into loops (avoids per-iteration ctor/dtor and
    // preserves loop-carried values), expression statements, forks, or nested funcs.
    void visit(AstLoop* nodep) override {
        VL_RESTORER(m_allowSink);
        m_allowSink = false;
        iterateChildrenConst(nodep);
    }
    void visit(AstExprStmt* nodep) override {
        VL_RESTORER(m_allowSink);
        m_allowSink = false;
        iterateChildrenConst(nodep);
    }
    void visit(AstFork* nodep) override {
        VL_RESTORER(m_allowSink);
        m_allowSink = false;
        iterateChildrenConst(nodep);
    }
    void visit(AstCFunc* nodep) override {
        VL_RESTORER(m_allowSink);
        m_allowSink = false;
        iterateChildrenConst(nodep);
    }
    void visit(AstCStmtUser* nodep) override {
        m_hasUserC = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstCExprUser* nodep) override {
        m_hasUserC = true;
        iterateChildrenConst(nodep);
    }
    void visit(AstNodeVarRef* nodep) override {
        const int idx1 = nodep->varp()->user2();
        if (idx1) {
            const size_t idx = static_cast<size_t>(idx1 - 1);
            m_lca[idx] = (m_lca[idx] == UNSET_SCOPE) ? m_curScope
                                                     : computeLca(m_lca[idx], m_curScope);
        }
        iterateChildrenConst(nodep);
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

    SinkLocalStringsVisitor() = default;

public:
    static size_t sink(AstCFunc* funcp) {
        if (!funcp->varsp() || !funcp->stmtsp()) return 0;
        std::vector<AstVar*> candidates;
        for (AstVar* const varp : funcp->varspList()) {
            if (varp->isFuncLocal() && varp->dtypep()->isString() && !varp->valuep()
                && !varp->lifetime().isStatic() && !varp->isSigPublic() && !varp->isParam()
                && !varp->isTrace() && !varp->isWrittenByDpi() && !varp->isReadByDpi()) {
                candidates.push_back(varp);
            }
        }
        if (candidates.empty()) return 0;

        SinkLocalStringsVisitor visitor;
        visitor.m_candidates = std::move(candidates);
        visitor.m_lca.assign(visitor.m_candidates.size(), UNSET_SCOPE);
        for (size_t i = 0; i < visitor.m_candidates.size(); ++i) {
            visitor.m_candidates[i]->user2(static_cast<int>(i + 1));
        }
        visitor.m_scopes.push_back(SinkScope{funcp, false, 0, 0, nullptr});

        // References from other function-level local initializers pin LCA to root (0).
        visitor.iterateAndNextConstNull(funcp->varsp());
        visitor.iterateAndNextConstNull(funcp->stmtsp());

        size_t sunk = 0;
        for (size_t i = 0; i < visitor.m_candidates.size(); ++i) {
            AstVar* const varp = visitor.m_candidates[i];
            if (visitor.m_hasUserC && !varp->isTemp()) continue;
            const size_t targetIdx = visitor.m_lca[i];
            if (targetIdx == UNSET_SCOPE || targetIdx == 0) continue;
            AstCLocalScope* const lscopep
                = visitor.getOrCreateLocalScope(visitor.m_scopes[targetIdx]);
            varp->unlinkFrBack();
            lscopep->addVarsp(varp);
            ++sunk;
        }
        return sunk;
    }
};

//######################################################################
// Premit state, as a visitor of each AstNode

class PremitVisitor final : public VNVisitor {
    // NODE STATE
    //  AstNodeExpr::user()     -> bool.  True if iterated already
    //  *::user3()              -> bool.  Used when visiting AstNodeAssign
    const VNUser1InUse m_inuser1;

    // STATE - across all visitors
    VDouble0 m_extractedToConstPool;  // Statistic tracking
    VDouble0 m_temporaryVarsCreated;  // Statistic tracking
    VDouble0 m_sunkStringVars;  // Statistic tracking

    // STATE - for current visit position (use VL_RESTORER)
    AstCFunc* m_cfuncp = nullptr;  // Current block
    size_t m_tmpVarCnt = 0;  // Number of temporary variables created inside a function
    AstNode* m_stmtp = nullptr;  // Current statement
    bool m_assignLhs = false;  // Inside assignment lhs, don't breakup extracts
    bool m_inCons = false;  // Inside a NodeCons, so not the root of a value

    // METHODS
    bool needsTemp(AstNodeExpr* nodep) {
        // Consider adding a temp for this expression.
        if (!m_stmtp) return false;  // Not under a statement
        if (nodep->user1SetOnce()) return false;  // Already processed
        if (!nodep->isWide()) return false;  // Not wide
        if (m_assignLhs) return false;  // This is an lvalue!
        UASSERT_OBJ(!VN_IS(nodep->firstAbovep(), ArraySel), nodep, "Should have been ignored");
        return true;
    }

    void checkNode(AstNodeExpr* nodep) {
        if (needsTemp(nodep)) createTemp(nodep);
    }

    // True if the value should be in the constant pool, rather than built where it is used
    static bool useConstPool(const AstNodeExpr* nodep) {
        uint64_t width = 0;
        bool hasData = false;
        bool hasDynamic = false;
        // Must be a tree of constants (see AstNodeExpr::isConstantTree), which can be emitted
        const bool emittable = nodep->forall([&](const AstNodeExpr* exprp) {
            if (VN_IS(exprp, NodeCons)) {
                const AstNodeDType* const dtypep = exprp->dtypep()->skipRefp();
                // A bounded queue discards and warns on overflow, which must happen at the
                // assignment, not once when the pool is constructed
                const AstQueueDType* const queueDtypep = VN_CAST(dtypep, QueueDType);
                if (queueDtypep && queueDtypep->boundp()) return false;
                hasDynamic |= dtypep->isDynamicallySized();
                return true;
            }
            const AstConst* const constp = VN_CAST(exprp, Const);
            if (!constp) return false;
            width += static_cast<uint64_t>(constp->widthWords()) * VL_EDATASIZE;
            hasData = true;
            return !constp->num().isFourState();
        });
        if (!emittable) return false;
        // Dynamically sized values allocate when built with data, so use the pool for them
        if (hasDynamic) return hasData;
        return width >= static_cast<uint64_t>(STATIC_CONST_MIN_WIDTH);
    }

    AstVarRef* isRhsOfAssignToVar(AstNodeExpr* nodep) {
        // If enclosing statement is an assign
        AstNodeAssign* const assignp = VN_CAST(m_stmtp, NodeAssign);
        if (!assignp) return nullptr;
        // of which 'nodep' is the RHS of
        if (assignp->rhsp() != nodep) return nullptr;
        // and the LHS is a sipmple variable reference
        AstVarRef* const lRefp = VN_CAST(assignp->lhsp(), VarRef);
        if (!lRefp) return nullptr;
        AstVar* const varp = lRefp->varp();
        // And the RHS does not use the same variable
        if (nodep->exists([varp](const AstVarRef* refp) { return refp->varp() == varp; })) {
            return nullptr;
        }
        // Then return the LHS reference
        return lRefp;
    }

    // Create a new temporary that can hold the value of the given expression
    AstVar* newTmpFor(AstNodeExpr* nodep) {
        FileLine* const flp = nodep->fileline();
        const std::string name = "__Vtemp_" + std::to_string(++m_tmpVarCnt);
        AstVar* const varp = new AstVar{flp, VVarType::STMTTEMP, name, nodep->dtypep()};
        varp->funcLocal(true);
        varp->noReset(true);
        m_cfuncp->addVarsp(varp);
        ++m_temporaryVarsCreated;
        return varp;
    }

    AstVar* createTemp(AstNodeExpr* nodep) {
        UASSERT_OBJ(m_stmtp, nodep, "Attempting to create temporary with no insertion point");
        UINFO(4, "createTemp: " << nodep);

        VNRelinker relinker;
        nodep->unlinkFrBack(&relinker);

        FileLine* const flp = nodep->fileline();
        AstVar* varp = nullptr;

        if (useConstPool(nodep)) {
            // Extract into constant pool.
            AstVarRef* const refp = V3ConstPool::find(nodep);
            varp = refp->varp();
            VL_DO_DANGLING(nodep->deleteTree(), nodep);
            ++m_extractedToConstPool;
            // Replace node with reference to the constant pool entry
            relinker.relink(refp);
        } else {
            // Keep as local temporary.
            varp = newTmpFor(nodep);
            // Assignment to put before the referencing statement
            AstVarRef* const refp = new AstVarRef{flp, varp, VAccess::WRITE};
            AstAssign* const assignp = new AstAssign{flp, refp, nodep};
            // Insert before the statement
            m_stmtp->addHereThisAsNext(assignp);
            // Replace node with VarRef to new Var
            relinker.relink(new AstVarRef{flp, varp, VAccess::READ});
        }

        // Return the temporary variable
        return varp;
    }

    void replaceWithOvrShift(AstNodeBiop* nodep) {
        FileLine* const flp = nodep->fileline();
        AstNodeExpr* const lhsp = nodep->lhsp()->unlinkFrBack();
        AstNodeExpr* const rhsp = nodep->rhsp()->unlinkFrBack();
        AstNodeExpr* newp = nullptr;
        if (VN_IS(nodep, ShiftL)) {
            newp = new AstShiftLOvr{flp, lhsp, rhsp};
        } else if (VN_IS(nodep, ShiftR)) {
            newp = new AstShiftROvr{flp, lhsp, rhsp};
        } else {
            newp = new AstShiftRSOvr{flp, lhsp, rhsp};
        }
        nodep->replaceWithKeepDType(newp);
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }

    void visitShift(AstNodeBiop* nodep) {
        UINFO(4, "  ShiftFix  " << nodep);
        UASSERT_OBJ(VN_IS(nodep, ShiftL) || VN_IS(nodep, ShiftR) || VN_IS(nodep, ShiftRS), nodep,
                    "Bad case");
        // Shift larger than the width of the type (overshift) is undefined behavour in C++
        // (in practice will shift by the wrapped shift amount). These are requierd to go to
        // zero/msbs, so replacing them here.
        FileLine* const flp = nodep->fileline();
        if (const AstConst* const shiftp = VN_CAST(nodep->rhsp(), Const)) {
            // Shift amount known to be constant. If oversized shift, replace with zero/msbs.
            // Otherwise we can leave the original shifts which have better constant folding
            // than the *Ovr versions.
            const bool isOversized
                = shiftp->num().mostSetBitP1() > 32
                  || (shiftp->num().toUInt() >= static_cast<uint32_t>(nodep->width()));
            if (isOversized) {
                // If signed shift, replace with replicated MSB
                if (VN_IS(nodep, ShiftRS)) {
                    AstNodeExpr* const lhsp = nodep->lhsp()->unlinkFrBack();
                    AstNodeExpr* const msbp = new AstSel{flp, lhsp, lhsp->widthMin() - 1, 1};
                    nodep->replaceWithKeepDType(new AstExtendS{flp, msbp, nodep->width()});
                    VL_DO_DANGLING(pushDeletep(nodep), nodep);
                    return;
                }
                // Unsigned. If pure, replace with zero
                if (nodep->lhsp()->isPure()) {
                    nodep->replaceWithKeepDType(
                        new AstConst{flp, AstConst::DTyped{}, nodep->dtypep()});
                    VL_DO_DANGLING(pushDeletep(nodep), nodep);
                    return;
                }
                // Impure. Keep shift
                if (!nodep->isWide()) {
                    replaceWithOvrShift(nodep);
                    return;
                }
            }
        } else {
            // Shift amount not known at compile time. Convert to *Ovr version. Don't need to do
            // if it would use a wide operation which works correctly at runtime, of if the max
            // value of the shift amount is less than the with of the shifted value.
            if (!nodep->isWide() && (nodep->width() < (1LL << nodep->rhsp()->widthMin()))) {
                replaceWithOvrShift(nodep);
                return;
            }
        }
        iterateChildren(nodep);
        checkNode(nodep);
    }

    static bool rhsReadsLhs(const AstNodeAssign* nodep) {
        const VNUser3InUse user3InUse;
        nodep->lhsp()->foreach([](const AstVarRef* refp) {
            if (refp->access().isWriteOrRW()) refp->varp()->user3(true);
        });
        return nodep->rhsp()->exists([](const AstVarRef* refp) {
            return refp->access().isReadOnly() && refp->varp()->user3();
        });
    }

    // VISITORS
    void visit(AstCFunc* nodep) override {
        UASSERT_OBJ(!m_cfuncp, nodep, "Should not nest");
        VL_RESTORER(m_cfuncp);
        VL_RESTORER(m_tmpVarCnt);
        m_cfuncp = nodep;
        m_tmpVarCnt = 0;
        iterateChildren(nodep);
        m_sunkStringVars += SinkLocalStringsVisitor::sink(nodep);
    }

    // VISITORS - Statements
#define START_STATEMENT_OR_RETURN(stmtp) \
    if (!m_cfuncp) return; \
    if ((stmtp)->user1SetOnce()) return; \
    VL_RESTORER(m_assignLhs); \
    VL_RESTORER(m_stmtp); \
    m_assignLhs = false; \
    m_stmtp = (stmtp);

    void visit(AstNodeAssign* nodep) override {
        START_STATEMENT_OR_RETURN(nodep);

        if (AstCvtArrayToPacked* const packedp = VN_CAST(nodep->lhsp(), CvtArrayToPacked)) {
            // AstCvtArrayToPacked is converted to VL_PACK, which returns rvalue,
            // so it shouldn't be on the LHS. It is now replaced with unpacking of RHS.
            AstNodeExpr* const exprLhsp = packedp->fromp()->unlinkFrBack();
            packedp->replaceWith(exprLhsp);
            VL_DO_DANGLING(pushDeletep(packedp), packedp);
            AstNodeExpr* const rhsp = nodep->rhsp()->unlinkFrBack();
            nodep->rhsp(new AstCvtPackedToArray{rhsp->fileline(), rhsp, exprLhsp->dtypep()});
            nodep->dtypeFrom(exprLhsp);
        }
        // Direct assignment to a simple variable
        if (VN_IS(nodep->lhsp(), VarRef) && !AstVar::scVarRecurse(nodep->lhsp())) {
            AstNode* const rhsp = nodep->rhsp();
            // Rhs is already a var ref, so nothing to do
            if (VN_IS(rhsp, VarRef) && !AstVar::scVarRecurse(rhsp)) return;
            if (VN_IS(rhsp, Cond)) {
                // Do replace Cond on RHS, even if a simple assignment
            } else if (!VN_IS(rhsp, Const)) {
                // Don't replace the rhs, it's already a simple assignment
                rhsp->user1(true);
            } else if (rhsp->widthWords() * VL_EDATASIZE < STATIC_CONST_MIN_WIDTH) {
                // It's a small constant, so nothing to do, otherwise will be put to const pool
                return;
            }
        }

        // If the RHS reads the LHS, we need a temporary unless the update is atomic
        const bool isAtomic = VN_IS(nodep->lhsp(), VarRef) && !nodep->lhsp()->isWide();
        if (!isAtomic && rhsReadsLhs(nodep)) {
            createTemp(nodep->rhsp());
        } else {
            iterateAndNextNull(nodep->rhsp());
        }

        m_assignLhs = true;  // Restored by VL_RESTORER in START_STATEMENT_OR_RETURN
        iterateAndNextNull(nodep->lhsp());

        // It's possible we end up with an 'a' = 'a' after expanding an AstCond
        if (AstVarRef* const rhsp = VN_CAST(nodep->rhsp(), VarRef)) {
            if (AstVarRef* const lhsp = VN_CAST(nodep->lhsp(), VarRef)) {
                if (lhsp->varp() == rhsp->varp()) {
                    VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
                }
            }
        }
    }
    void visit(AstDisplay* nodep) override {
        START_STATEMENT_OR_RETURN(nodep);
        iterateChildren(nodep);
        if (v3Global.opt.autoflush()) {
            const AstNode* searchp = nodep->nextp();
            while (searchp && VN_IS(searchp, Comment)) searchp = searchp->nextp();
            if (searchp && VN_IS(searchp, Display)
                && AstNode::sameGateTree(nodep->filep(), VN_AS(searchp, Display)->filep())) {
                // There's another display next; we can just wait to flush
            } else {
                UINFO(4, "Autoflush " << nodep);
                nodep->addNextHere(
                    new AstFFlush{nodep->fileline(),
                                  nodep->filep() ? nodep->filep()->cloneTreePure(true) : nullptr});
            }
        }
    }
    void visit(AstWriteMem* nodep) override {
        // Task lowering and scheduling put every memory dump inside a C++ function.
        UASSERT_OBJ(m_cfuncp, nodep, "Memory dump not under CFunc");
        START_STATEMENT_OR_RETURN(nodep);
        iterateChildren(nodep);
        // Memory dumps take an address, so force-aware reads need stable storage.
        // Keep temporaries created here or while visiting a wide memory expression.
        if (const AstVarRef* const refp = VN_CAST(nodep->memp(), VarRef)) {
            refp->varp()->noSubst(true);
        } else {
            createTemp(nodep->memp())->noSubst(true);
        }
    }
    void visit(AstNodeStmt* nodep) override {
        START_STATEMENT_OR_RETURN(nodep);
        iterateChildren(nodep);
    }

#undef START_STATEMENT_OR_RETURN

    // VISITORS - Expressions
    void visit(AstShiftL* nodep) override { visitShift(nodep); }
    void visit(AstShiftR* nodep) override { visitShift(nodep); }
    void visit(AstShiftRS* nodep) override { visitShift(nodep); }

    void visit(AstConst* nodep) override { checkNode(nodep); }
    // Operators
    void visit(AstNodeTermop* nodep) override { checkNode(nodep); }
    void visit(AstNodeUniop* nodep) override {
        iterateChildren(nodep);
        checkNode(nodep);
    }
    void visit(AstNodeBiop* nodep) override {
        iterateChildren(nodep);
        checkNode(nodep);
    }
    void visit(AstRand* nodep) override {
        iterateChildren(nodep);
        checkNode(nodep);
    }
    void visit(AstRandRNG* nodep) override {
        iterateChildren(nodep);
        checkNode(nodep);
    }
    void visit(AstCExprUser* nodep) override {
        iterateChildren(nodep);
        checkNode(nodep);
    }
    void visit(AstCMethodHard* nodep) override {
        iterateChildren(nodep);
        checkNode(nodep);
    }
    void visit(AstCvtArrayToPacked* nodep) override {
        iterateChildren(nodep);
        checkNode(nodep);
    }
    void visit(AstCvtPackedToArray* nodep) override {
        iterateChildren(nodep);
        checkNode(nodep);
        if (!VN_IS(nodep->backp(), NodeAssign)) createTemp(nodep);
    }
    void visit(AstCvtQueueToUnpack* nodep) override {
        iterateChildren(nodep);
        checkNode(nodep);
    }
    void visit(AstCvtUnpackToQueue* nodep) override {
        iterateChildren(nodep);
        checkNode(nodep);
    }
    void visit(AstSel* nodep) override {
        iterateAndNextNull(nodep->fromp());
        {  // Only the 'from' is part of the assignment LHS
            VL_RESTORER(m_assignLhs);
            m_assignLhs = false;
            iterateAndNextNull(nodep->lsbp());
            // AstSel::widthp() must remain a constant, so not iterating
        }
        checkNode(nodep);
    }
    void visit(AstArraySel* nodep) override {
        iterateAndNextNull(nodep->fromp());
        {  // Only the 'from' is part of the assignment LHS
            VL_RESTORER(m_assignLhs);
            m_assignLhs = false;
            iterateAndNextNull(nodep->bitp());
        }
        // ArraySel are just pointer arithmetic and should never be replaced
    }
    void visit(AstAssocSel* nodep) override {
        iterateAndNextNull(nodep->fromp());
        {  // Only the 'from' is part of the assignment LHS
            VL_RESTORER(m_assignLhs);
            m_assignLhs = false;
            iterateAndNextNull(nodep->bitp());
        }
        checkNode(nodep);
    }
    void visit(AstNodeCons* nodep) override {
        // Only lift whole values, as editing the parts of a constant would make it non-constant
        if (!m_inCons && nodep->isConstantTree()) {
            if (m_stmtp && useConstPool(nodep)) {
                nodep->replaceWith(V3ConstPool::find(nodep));
                VL_DO_DANGLING(pushDeletep(nodep), nodep);
                ++m_extractedToConstPool;
            }
            return;
        }
        VL_RESTORER(m_inCons);
        m_inCons = true;
        iterateChildren(nodep);
    }
    // Const associative array keys are emitted as initializers, so need no temporary
    void visit(AstConsAssocItem* nodep) override {
        if (!VN_IS(nodep->keyp(), Const)) iterate(nodep->keyp());
        iterate(nodep->valuep());
    }
    void visit(AstMatchMasked* nodep) override {
        iterateChildren(nodep);
        if (!nodep->user1SetOnce()) {
            // Don't want this replicated by V3Expand
            AstVar* const varp = createTemp(nodep);
            varp->noSubst(true);  // Do not re-inline in V3Subst
        }
    }
    void visit(AstCond* nodep) override {
        // Convert AstCond to AstIf in order to avoid evaluating
        // sub-expressions in both branches unconditionally.
        if (needsTemp(nodep)) {
            // Check if LHS variable could be used directly
            AstVarRef* const lRefp = isRhsOfAssignToVar(nodep);
            // If not, create a new temporary variable
            AstVar* varp = lRefp ? lRefp->varp() : newTmpFor(nodep);
            // Can't substitute across basic blocks
            varp->noSubst(true);

            FileLine* const flp = nodep->fileline();
            // Create 'then' assignment
            AstVarRef* const thenRefp = new AstVarRef{flp, varp, VAccess::WRITE};
            if (lRefp) thenRefp->selfPointer(lRefp->selfPointer());
            AstNodeExpr* const thenExprp = nodep->thenp()->unlinkFrBack();
            AstAssign* const thenAsspp = new AstAssign{flp, thenRefp, thenExprp};
            // Create 'else' assignment
            AstVarRef* const elseRefp = new AstVarRef{flp, varp, VAccess::WRITE};
            if (lRefp) elseRefp->selfPointer(lRefp->selfPointer());
            AstNodeExpr* const elseExprp = nodep->elsep()->unlinkFrBack();
            AstAssign* const elseAsspp = new AstAssign{flp, elseRefp, elseExprp};
            // Creae 'if' and insert it before the statement
            AstNodeExpr* const condp = nodep->condp()->unlinkFrBack();
            AstIf* const ifp = new AstIf{flp, condp, thenAsspp, elseAsspp};
            m_stmtp->addHereThisAsNext(ifp);
            // Replace the AstCond with the result variable
            nodep->replaceWith(new AstVarRef{flp, varp, VAccess::READ});
            VL_DO_DANGLING(pushDeletep(nodep), nodep);
            // Splitting to multiple statements can change purity
            VIsCached::clearCacheTree();
            // Iterate the resulting assignments
            iterate(ifp);
            return;
        }
        iterateChildren(nodep);
    }
    void visit(AstSFormatF* nodep) override {
        iterateChildren(nodep);
        // Any strings sent to a display must be var of string data type,
        // to avoid passing a pointer to a temporary.
        AstNodeExpr* exprsp = nodep->exprsp();
        if (nodep->exprFormat()) {
            exprsp = VN_AS(exprsp->nextp(), NodeExpr);
            for (AstNode* const argp : VNList<AstNode>{exprsp}) {
                const AstSFormatArg* const fargp = VN_CAST(argp, SFormatArg);
                if (fargp && fargp->formatAttr().isEnum()) {
                    // Evaluate the format before materializing enum arguments.
                    AstVar* const varp = createTemp(nodep->exprsp());
                    varp->noSubst(true);
                    break;
                }
            }
        }
        for (AstNodeExpr* const argp : VNList<AstNodeExpr>{exprsp}) {
            AstSFormatArg* const fargp = VN_CAST(argp, SFormatArg);
            AstNodeExpr* const subargp = fargp ? fargp->exprp() : argp;
            if (fargp && fargp->formatAttr().isEnum()) {
                // The name lookup must see the same value as the numeric argument.
                AstVar* const valueVarp = createTemp(subargp);
                valueVarp->noSubst(true);
                if (!VN_IS(fargp->namep(), VarRef)) {
                    AstVar* const nameVarp = createTemp(fargp->namep());
                    nameVarp->noSubst(true);
                }
                continue;
            }
            // Must avoid taking address of rvalue, so even Const needs a temp
            if (subargp->isString() && !VN_IS(subargp, VarRef)) {
                AstVar* const varp = createTemp(subargp);
                // Do not remove VarRefs to this in V3Const
                varp->noSubst(true);
            }
        }
    }

    //--------------------
    // Default: Just iterate
    void visit(AstVar*) override {}  // Don't hit varrefs under vars
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit PremitVisitor(AstNetlist* nodep) { iterate(nodep); }
    ~PremitVisitor() override {
        V3Stats::addStat("Optimizations, Prelim extracted value to ConstPool",
                         m_extractedToConstPool);
        V3Stats::addStat("Optimizations, Prelim temporary variables created",
                         m_temporaryVarsCreated);
        V3Stats::addStat("Optimizations, Prelim string locals sunk", m_sunkStringVars);
    }
};

//######################################################################
// Premit class functions

void V3Premit::premitAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    { PremitVisitor{nodep}; }  // Destruct before checking
    V3Global::dumpCheckGlobalTree("premit", 0, dumpTreeEitherLevel() >= 3);
}
