// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Precompile classes and packages into libraries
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

#ifndef VERILATOR_V3PRECOMPILEDLIB_H_
#define VERILATOR_V3PRECOMPILEDLIB_H_

#include "config_build.h"
#include "verilatedos.h"

class AstNetlist;
class AstNodeFTask;
class AstClass;
class AstVar;
class AstNode;

//============================================================================

class V3PrecompiledLib final {
public:
    static void createHeader(AstNetlist* rootp) VL_MT_DISABLED;
    static void finishHeader(AstNetlist* rootp) VL_MT_DISABLED;
    static void linkLibs(AstNetlist* rootp) VL_MT_DISABLED;
    static bool fromPrecompiledLib(const AstNode* nodep);
    static bool libScopeStorage(const AstVar* varp, bool insideClass);
    static bool publishedAbi(const AstNodeFTask* nodep);
    static bool generatedAbi(const AstNodeFTask* nodep, const AstClass* classp);
};

#endif  // Guard
