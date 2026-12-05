// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Break always into sensitivity block domains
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

#ifndef VERILATOR_V3SCOPE_H_
#define VERILATOR_V3SCOPE_H_

#include "config_build.h"
#include "verilatedos.h"

#include <unordered_map>
#include <vector>

class AstNetlist;
class AstVar;
class AstVarScope;

//============================================================================

class V3Scope final {
public:
    using VarScopesOfVar = std::unordered_map<const AstVar*, std::vector<AstVarScope*>>;
    using ProxyOfVar = std::unordered_map<const AstVar*, AstVarScope*>;

    static void scopeAll(AstNetlist* nodep) VL_MT_DISABLED;
    // For each member that may change of the interfaces that virtual interfaces may select, the
    // variables of the member in all instances
    static VarScopesOfVar virtIfaceVscps(AstNetlist* nodep) VL_MT_DISABLED;
    // For each interface member accessed through a virtual interface, its shared proxy variable
    static ProxyOfVar virtIfaceProxies(AstNetlist* nodep) VL_MT_DISABLED;
};

#endif  // Guard
