// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Pre C-Emit stage changes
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

#ifndef VERILATOR_V3CLASS_H_
#define VERILATOR_V3CLASS_H_

#include "config_build.h"
#include "verilatedos.h"

class AstClass;
class AstNetlist;
class AstNode;

//============================================================================

class V3Class final {
public:
    static void checkMemberAccess(AstNode* nodep, AstNode* defp, const AstClass* defClassp,
                                  const AstClass* refClassp) VL_MT_DISABLED;
    static void classAll(AstNetlist* nodep) VL_MT_DISABLED;
};

#endif  // Guard
