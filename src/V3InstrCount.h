// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Estimate instruction count to run the logic
//                         we would generate for any given AST subtree.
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

#ifndef VERILATOR_V3INSTRCOUNT_H_
#define VERILATOR_V3INSTRCOUNT_H_

#include "config_build.h"
#include "verilatedos.h"

#include <unordered_map>

class AstIf;
class AstNode;
class VBranchPred;

class V3InstrCount final {
public:
    // Branch predictions of AstIfs
    using Predictions = std::unordered_map<const AstIf*, VBranchPred>;

    // Return the estimate count of instructions we'd incur while running
    // code in and under nodep.
    //
    // This is a rough estimate; we don't know what path we'll take through
    // conditionals in nodep, so we assume we take the longest path.
    //
    // If nodep is an AstActive, returns 0.
    // If nodep contains nested AstActives, raises an error.
    //
    // If assertNoDups is true, marks user1 on each AstNode scanned.  Then
    // if we see the same node twice (across more than one call to count,
    // potentially) raises an error.
    // Optional osp is stream to dump critical path to.
    //
    // Also predicts each AstIf without a prediction yet, see V3Branch.
    static uint64_t count(AstNode* nodep, bool assertNoDups,
                          std::ostream* osp = nullptr) VL_MT_DISABLED;
    // As count(nodep, false), but does not set branch predictions: instead of setting the
    // prediction of each AstIf without one, records it (if not unknown) in predictions.
    // Like count(), it still uses user2 as scratch while counting.
    static uint64_t count(AstNode* nodep, Predictions& predictions) VL_MT_DISABLED;
};

#endif  // guard
