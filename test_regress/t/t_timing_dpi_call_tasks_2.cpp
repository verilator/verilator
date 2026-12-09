// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: Second translation unit for timing DPI task calls
//
// This file ONLY is placed under the Creative Commons Public Domain, for
// any use, without warranty, 2026 by Antmicro.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

#include <svdpi.h>

#ifdef VERILATOR
#include "verilated_dpi.h"
#endif

extern "C" {

extern void export_nonsuspendable_task(unsigned int i, unsigned int* o);

int dpi_import3(unsigned int* o) {
    static unsigned int n = 0;
    export_nonsuspendable_task(3, &n);
    *o = n;
    return 0;
}
}
