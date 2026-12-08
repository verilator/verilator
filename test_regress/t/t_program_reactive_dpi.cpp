// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include <svdpi.h>

#ifdef __cplusplus
extern "C" {
#endif

extern void export_wait(int* o);

int dpi_import(int* o) {
    export_wait(o);
    return 0;
}

#ifdef __cplusplus
}
#endif
