// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Prepare AST for features features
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

#ifndef _V3TIMING_H_
#define _V3TIMING_H_

#include "config_build.h"
#include "verilatedos.h"

#include "V3Ast.h"

//============================================================================

class V3Timing final {
public:
    static void timingAll(AstNetlist* nodep) VL_MT_DISABLED;
    // Scale a delay in the given time unit to design precision ticks, rounding real delays to the
    // given module time precision; #1step is one tick
    static AstNodeExpr* delayToTicks(AstNodeExpr* valuep, VTimescale timeunit,
                                     VTimescale timeprecision) VL_MT_DISABLED;
};

#endif  // Guard
