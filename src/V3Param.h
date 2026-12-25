// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Param modules/signals together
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

#ifndef VERILATOR_V3PARAM_H_
#define VERILATOR_V3PARAM_H_

#include "config_build.h"
#include "verilatedos.h"

class AstNetlist;
class AstNode;

//============================================================================

class V3Param final {
public:
    static void param(AstNetlist* rootp) VL_MT_DISABLED;
    static void finalizeDeferredParams(AstNetlist* rootp) VL_MT_DISABLED;
    // Internal error if any live node refers into a retired template
    static void checkTemplateIsolation(AstNetlist* rootp) VL_MT_DISABLED;
#ifdef VL_ASAN_WRITES
    static void forgetLockedNode(const AstNode* nodep);
#endif
    static void selfTest() VL_MT_DISABLED;
};

#endif  // Guard
