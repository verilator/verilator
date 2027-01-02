// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Control flow graph (CFG) builder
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
// Control flow graph (CFG) builder
//
//*************************************************************************

#include "config_build.h"
#include "verilatedos.h"

#include "V3Ast.h"
#include "V3Cfg.h"
#include "V3EmitV.h"

#include <unordered_map>

VL_DEFINE_DEBUG_FUNCTIONS;

class CfgBuilder final : public VNVisitorConst {
    // STATE
    // The graph being built
    std::unique_ptr<CfgGraph> m_cfgp{new CfgGraph};
    // Current basic block to add statements to
    CfgBlock* m_currBBp = nullptr;
    // Continuation block for given JumpBlock
    std::unordered_map<AstJumpBlock*, CfgBlock*> m_jumpBlockContp;
    // Continuation block for given Loop
    std::unordered_map<AstLoop*, CfgBlock*> m_loopContp;

    // METHODS

    // Add the given statement to the current CfgBlock
    void addStmt(AstNodeStmt* nodep) { m_currBBp->m_stmtps.emplace_back(nodep); }

    // Used to handle statements an earlier pass has removed
    void removedBy(AstNodeStmt* nodep, const char* passp) {  // LCOV_EXCL_START
        nodep->v3fatalSrc(nodep->typeName() << " should have been removed by " << passp);
    }  // LCOV_EXCL_STOP

    // VISITORS

    // Only statements are visited
    void visit(AstNode* nodep) override {
        nodep->v3fatalSrc("Non-statement node in CFG builder: " << nodep->typeName());
    }

    // Every statement is handled explicitly below
    void visit(AstNodeStmt* nodep) override {  // LCOV_EXCL_START
        nodep->v3fatalSrc("Unhandled statement in CFG builder: " << nodep->typeName());
    }  // LCOV_EXCL_STOP

    // Statements removed by earlier passes
    // LCOV_EXCL_START
    void visit(AstAssertCtl* nodep) override { removedBy(nodep, "V3Assert"); }
    void visit(AstAssignCompound* nodep) override { removedBy(nodep, "V3LinkInc"); }
    void visit(AstAssignCont* nodep) override { removedBy(nodep, "V3Force"); }
    void visit(AstAssignForce* nodep) override { removedBy(nodep, "V3Force"); }
    void visit(AstBegin* nodep) override { removedBy(nodep, "V3Begin"); }
    void visit(AstBreak* nodep) override { removedBy(nodep, "V3LinkJump"); }
    void visit(AstCase* nodep) override { removedBy(nodep, "V3Case"); }
    void visit(AstContinue* nodep) override { removedBy(nodep, "V3LinkJump"); }
    void visit(AstDeassign* nodep) override { removedBy(nodep, "V3Force"); }
    void visit(AstDisable* nodep) override { removedBy(nodep, "V3LinkJump"); }
    void visit(AstDisableTargetBody* nodep) override { removedBy(nodep, "V3Assert"); }
    void visit(AstForeach* nodep) override { removedBy(nodep, "V3Begin"); }
    void visit(AstInitialAutomaticStmt* nodep) override { removedBy(nodep, "V3Begin"); }
    void visit(AstInitialStaticStmt* nodep) override { removedBy(nodep, "V3Begin"); }
    void visit(AstMonitorOff* nodep) override { removedBy(nodep, "V3Assert"); }
    void visit(AstNodeCoverOrAssert* nodep) override { removedBy(nodep, "V3Assert"); }
    void visit(AstPExprClause* nodep) override { removedBy(nodep, "V3Assert"); }
    void visit(AstRSBreak* nodep) override { removedBy(nodep, "V3RandSequence"); }
    void visit(AstRSProdItem* nodep) override { removedBy(nodep, "V3RandSequence"); }
    void visit(AstRSReturn* nodep) override { removedBy(nodep, "V3RandSequence"); }
    void visit(AstRandCase* nodep) override { removedBy(nodep, "V3Randomize"); }
    void visit(AstRandSequence* nodep) override { removedBy(nodep, "V3RandSequence"); }
    void visit(AstRelease* nodep) override { removedBy(nodep, "V3Force"); }
    void visit(AstRepeat* nodep) override { removedBy(nodep, "V3LinkJump"); }
    void visit(AstReturn* nodep) override { removedBy(nodep, "V3LinkJump"); }
    void visit(AstStmtPragma* nodep) override { removedBy(nodep, "V3LinkResolve/V3Coverage"); }
    // LCOV_EXCL_STOP

    // Simple non control-flow statements
    void visit(AstAssign* nodep) override { addStmt(nodep); }
    void visit(AstAssignW* nodep) override { addStmt(nodep); }
    void visit(AstCAwait* nodep) override { addStmt(nodep); }
    void visit(AstCStmt* nodep) override { addStmt(nodep); }
    void visit(AstCStmtUser* nodep) override { addStmt(nodep); }
    void visit(AstComment*) override {}  // ignore entirely
    void visit(AstCoverInc* nodep) override { addStmt(nodep); }
    void visit(AstDeferredAssertFlush* nodep) override { addStmt(nodep); }
    void visit(AstDisableFork* nodep) override { addStmt(nodep); }
    void visit(AstDisplay* nodep) override { addStmt(nodep); }
    void visit(AstDumpCtl* nodep) override { addStmt(nodep); }
    void visit(AstFClose* nodep) override { addStmt(nodep); }
    void visit(AstFFlush* nodep) override { addStmt(nodep); }
    void visit(AstFinish* nodep) override { addStmt(nodep); }
    void visit(AstFireEvent* nodep) override { addStmt(nodep); }
    void visit(AstFork* nodep) override { addStmt(nodep); }
    void visit(AstNbaEnqueue* nodep) override { addStmt(nodep); }
    void visit(AstNodeReadWriteMem* nodep) override { addStmt(nodep); }
    void visit(AstPrintTimeScale* nodep) override { addStmt(nodep); }
    void visit(AstSFormat* nodep) override { addStmt(nodep); }
    void visit(AstStackTraceT* nodep) override { addStmt(nodep); }
    void visit(AstStmtExpr* nodep) override { addStmt(nodep); }
    void visit(AstStop* nodep) override { addStmt(nodep); }
    void visit(AstSystemT* nodep) override { addStmt(nodep); }
    void visit(AstTimeFormat* nodep) override { addStmt(nodep); }
    void visit(AstWaitFork* nodep) override { addStmt(nodep); }

    // Timing control statements, followed by the statements under them
    void visit(AstDelay* nodep) override {
        addStmt(nodep);
        iterateAndNextConstNull(nodep->stmtsp());
    }
    void visit(AstEventControl* nodep) override {
        addStmt(nodep);
        iterateAndNextConstNull(nodep->stmtsp());
    }
    void visit(AstWait* nodep) override {
        addStmt(nodep);
        iterateAndNextConstNull(nodep->stmtsp());
    }

    // Control flow statements
    void visit(AstIf* nodep) override {
        // Add terminator statement to current block - semantically the condition check only ...
        addStmt(nodep);

        // Create then/else/continuation blocks
        CfgBlock* const thenBBp = m_cfgp->addBlock();
        CfgBlock* const elseBBp = m_cfgp->addBlock();
        CfgBlock* const contBBp = m_cfgp->addBlock();
        m_cfgp->addTakenEdge(m_currBBp, thenBBp);
        m_cfgp->addUntknEdge(m_currBBp, elseBBp);

        // Build then branch
        m_currBBp = thenBBp;
        iterateAndNextConstNull(nodep->thensp());
        m_cfgp->addTakenEdge(m_currBBp, contBBp);

        // Build else branch
        m_currBBp = elseBBp;
        iterateAndNextConstNull(nodep->elsesp());
        m_cfgp->addTakenEdge(m_currBBp, contBBp);

        // Set continuation
        m_currBBp = contBBp;
    }
    void visit(AstLoop* nodep) override {
        UASSERT_OBJ(!nodep->contsp(), nodep, "'contsp' only used before LinkJump");

        // Don't acutally need to add this 'nodep' to any block

        // Create continuation block
        CfgBlock* const contBBp = m_cfgp->addBlock();
        const bool newEntry = m_loopContp.emplace(nodep, contBBp).second;
        UASSERT_OBJ(newEntry, nodep, "AstLoop visited twice");

        // Create the body block
        CfgBlock* const bodyBBp = m_cfgp->addBlock();
        m_cfgp->addTakenEdge(m_currBBp, bodyBBp);

        // Build the body
        m_currBBp = bodyBBp;
        iterateAndNextConstNull(nodep->stmtsp());
        m_cfgp->addTakenEdge(m_currBBp, bodyBBp);

        // Set continuation
        m_currBBp = contBBp;
    }
    void visit(AstLoopTest* nodep) override {
        // Add terminator statement to current block - semantically the condition check only ...
        addStmt(nodep);

        // Create continuation blocks
        CfgBlock* const contBBp = m_cfgp->addBlock();
        m_cfgp->addTakenEdge(m_currBBp, contBBp);
        m_cfgp->addUntknEdge(m_currBBp, m_loopContp.at(nodep->loopp()));

        // Set continuation
        m_currBBp = contBBp;
    }
    void visit(AstJumpBlock* nodep) override {
        // Don't acutally need to add this 'nodep' to any block

        // Create continuation block
        CfgBlock* const contBBp = m_cfgp->addBlock();
        const bool newEntry = m_jumpBlockContp.emplace(nodep, contBBp).second;
        UASSERT_OBJ(newEntry, nodep, "AstJumpBlock visited twice");

        // Build the body
        iterateAndNextConstNull(nodep->stmtsp());
        m_cfgp->addTakenEdge(m_currBBp, contBBp);

        // Set continuation
        m_currBBp = contBBp;
    }
    void visit(AstJumpGo* nodep) override {
        // Don't acutally need to add this 'nodep' to any block

        // Make current block go to the continuation of the JumpBlock
        m_cfgp->addTakenEdge(m_currBBp, m_jumpBlockContp.at(nodep->blockp()));

        // Statements after a JumpGo are unreachable, put them in a new block removed below
        m_currBBp = m_cfgp->addBlock();
    }

    // CONSTRUCTOR
    explicit CfgBuilder(AstNodeStmt* stmtsp) {
        // Build the graph, starting from the entry block
        m_currBBp = m_cfgp->addBlock();
        m_cfgp->m_enterp = m_currBBp;
        // Visit each statement to build the control flow graph
        iterateAndNextConstNull(stmtsp);
        // The final block is the exit block
        m_cfgp->m_exitp = m_currBBp;
        // Remove blocks not reachable from the entry. These can form loops, e.g. after a JumpGo.
        {
            for (V3GraphVertex& vtx : m_cfgp->vertices()) vtx.user(0);
            std::vector<V3GraphVertex*> stack{m_cfgp->m_enterp};
            m_cfgp->m_enterp->user(1);
            while (!stack.empty()) {
                V3GraphVertex* const vtxp = stack.back();
                stack.pop_back();
                for (V3GraphEdge& edge : vtxp->outEdges()) {
                    V3GraphVertex* const succp = edge.top();
                    if (succp->user()) continue;
                    succp->user(1);
                    stack.push_back(succp);
                }
            }
            std::vector<V3GraphVertex*> unreachableps;
            for (V3GraphVertex& vtx : m_cfgp->vertices()) {
                if (&vtx == m_cfgp->m_enterp || &vtx == m_cfgp->m_exitp) continue;
                UASSERT_OBJ(!vtx.outEmpty(), &vtx, "Block with no successor other than exit");
                if (vtx.user()) continue;
                m_cfgp->m_nEdges -= vtx.outEdges().size();
                unreachableps.push_back(&vtx);
            }
            for (V3GraphVertex* const vtxp : unreachableps) {
                --m_cfgp->m_nBlocks;
                VL_DO_DANGLING(vtxp->unlinkDelete(m_cfgp.get()), vtxp);
            }
        }
        // Dump the initial graph
        if (dumpGraphLevel() >= 9) {
            m_cfgp->rpoBlocks();
            m_cfgp->dumpDotFilePrefixed("cfg-builder-initial");
        }
        // Minimize it
        m_cfgp->minimize();
        // Dump the final graph
        if (dumpGraphLevel() >= 8) m_cfgp->dumpDotFilePrefixed("cfg-builder");
    }

public:
    static std::unique_ptr<CfgGraph> apply(AstNodeStmt* stmtsp) {
        return std::move(CfgBuilder{stmtsp}.m_cfgp);
    }
};

std::unique_ptr<CfgGraph> CfgGraph::build(AstNodeStmt* stmtsp) {
    return CfgBuilder::apply(stmtsp);
}
