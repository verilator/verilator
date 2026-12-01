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

#ifndef VERILATOR_V3STATICPREFIX_H_
#define VERILATOR_V3STATICPREFIX_H_

#include "config_build.h"
#include "verilatedos.h"

#include <unordered_set>

class AstNode;
class AstVarScope;

//============================================================================

class V3StaticPrefix final {
public:
    // The variables the given node reads a longest static prefix of, that it
    // does not also write. Writes to variables with ignoreSchedWrite() do not count.
    static std::unordered_set<const AstVarScope*>
    readNotWritten(const AstNode* nodep) VL_MT_DISABLED;
};

#endif  // Guard
