// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Builder for sensitivity checking expressions.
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

#ifndef VERILATOR_V3SENEXPRBUILDER_H_
#define VERILATOR_V3SENEXPRBUILDER_H_

#include "config_build.h"
#include "verilatedos.h"

#include "V3Ast.h"
#include "V3UniqueNames.h"

//######################################################################
// SenExprBuilder constructs the expressions used to compute if an
// AstSenTree have triggered

class SenExprBuilder final {
public:
    // TYPES
    struct Results final {
        std::vector<AstNodeStmt*> m_inits;  // Initialization statements for previous values
        std::vector<AstNodeStmt*> m_preUpdates;  // Pre update assignments
        std::vector<AstNodeStmt*> m_postUpdates;  // Post update assignments
        std::vector<AstVar*> m_vars;  // Created temporary variables
    };

private:
    // STATE
    AstScope* const m_scopep;  // The scope
    const bool m_dynamic;  // Whether building dynamic trigger expressions for coroutines

    Results m_results;  // The builder result

    std::unordered_map<VNRef<AstNode>, AstVarScope*> m_prev;  // The 'previous value' signals
    std::unordered_map<VNRef<AstNode>, AstVarScope*> m_curr;  // The 'current value' signals
    std::unordered_set<VNRef<AstNode>> m_hasPreUpdate;  // Whether the given sen expression already
                                                        // has an update statement in m_preUpdates
    std::unordered_set<VNRef<AstNode>> m_hasPostUpdate;  // Likewise for m_postUpdates
    AstVarScope* m_eventFireSeqVscp = nullptr;  // Snapshot of global event fire sequence

    V3UniqueNames m_prevNames;  // For generating unique temporary names

    // METHODS
    static bool isSupportedDType(AstNodeDType* dtypep) VL_MT_DISABLED;
    static bool isSimpleExpr(const AstNode* exprp) VL_MT_DISABLED;
    // Whether a reference may be null: a class reference or a virtual interface
    static bool isNullableRef(const AstNodeExpr* refp) VL_MT_DISABLED;
    // Bases of member accesses and method calls through nullable references, in traversal
    // order. makeNullGuard walks this backwards so an outer base is checked before a nested one.
    static std::vector<const AstNodeExpr*> nullableBases(const AstNodeExpr* exprp) VL_MT_DISABLED;
    static AstNodeExpr* makeNullGuard(FileLine* flp,
                                      const std::vector<const AstNodeExpr*>& bases) VL_MT_DISABLED;
    // Wrap a statement with null checks: if (base1 != null && base2 != null) stmt
    AstNodeStmt*
    wrapStmtWithNullChecks(FileLine* flp, AstNodeStmt* stmtp,
                           const std::vector<const AstNodeExpr*>& bases) VL_MT_DISABLED;
    // Wrap a trigger expression with null checks: (base1 != null && base2 != null) ? expr : 0
    AstNodeExpr*
    wrapExprWithNullChecks(FileLine* flp, AstNodeExpr* exprp,
                           const std::vector<const AstNodeExpr*>& bases) VL_MT_DISABLED;

    AstVarScope* createTemp(const std::string& name, AstNodeDType* dtypep) VL_MT_DISABLED;
    AstVarScope* createTemp(AstNodeExpr* exprp) VL_MT_DISABLED;
    AstNodeExpr* getCurr(AstNodeExpr* exprp) VL_MT_DISABLED;
    AstVarScope* getPrev(AstNodeExpr* exprp) VL_MT_DISABLED;
    std::pair<AstNodeExpr*, bool> createTerm(const AstSenItem* senItemp) VL_MT_DISABLED;

public:
    // Returns the expression computing the trigger, and a bool indicating that
    // this trigger should be fired on the first evaluation (at initialization)
    std::pair<AstNodeExpr*, bool> build(const AstSenItem* senItemp) VL_MT_DISABLED;

    // Like above, but for a whole SenTree
    std::pair<AstNodeExpr*, bool> build(const AstSenTree* senTreep) VL_MT_DISABLED;

    // Guard an expression against nullable bases, for consumers that evaluate it
    // outside the trigger update statements.
    AstNodeExpr* guardExpr(AstNodeExpr* exprp) VL_MT_DISABLED;

    Results getResultsAndClearUpdates() VL_MT_DISABLED;
    Results getAndClearResults() VL_MT_DISABLED;

    // CONSTRUCTOR
    // The prefix must differ between builders that add temporaries to the same module
    SenExprBuilder(AstScope* scopep, const std::string& prevNamePrefix, bool dynamic = false)
        : m_scopep{scopep}
        , m_dynamic{dynamic}
        , m_prevNames{prevNamePrefix} {}
};

#endif  // Guard
