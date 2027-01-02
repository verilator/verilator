// -*- mode: C++; c-file-style: "cc-mode" -*-
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include VM_PREFIX_INCLUDE

using namespace sc_core;

int sc_main(int, char**) {
    sc_signal<bool> clk;
    sc_signal<bool> in;
    sc_signal<bool> out;
    VM_PREFIX tb{"tb"};
    tb.clk(clk);
    tb.in(in);
    tb.out(out);
    sc_start(0, SC_PS);
    tb.final();
    VL_PRINTF("*-* All Finished *-*\n");
    return 0;
}
