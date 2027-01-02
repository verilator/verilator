// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2026 Hajime Noborito
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************

#include "svdpi.h"

#if defined(VERILATOR)
#include VM_PREFIX_INCLUDE_DPI
#else
extern "C" {
extern int get_q_dpi();
extern int dpi_call_export();
extern int dpi_pure_id(int x);
}
#endif

int dpi_call_export() { return get_q_dpi(); }
int dpi_pure_id(int x) { return x; }
