// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Link modules/signals together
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

#ifndef VERILATOR_V3LINKPARSE_H_
#define VERILATOR_V3LINKPARSE_H_

#include "config_build.h"
#include "verilatedos.h"

#include <string>
#include <unordered_set>

class AstNetlist;
class AstNodeModule;

//============================================================================

class V3LinkParse final {
public:
    static std::unordered_set<std::string>
    dupBareNonAnsiPortNames(const AstNodeModule* modp) VL_MT_DISABLED;
    static void linkParse(AstNetlist* rootp) VL_MT_DISABLED;
};

#endif  // Guard
