// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: DPI-hook slot bound after the first eval() is diagnosed
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include VM_PREFIX_INCLUDE
#include "verilated.h"

#include <svdpi.h>

// The binding comes too late, so no target is hooked and the callback is never called
extern "C" char cb_late(int, svBit, const svLogicVecVal*) {
    vl_fatal(__FILE__, __LINE__, "cb_late", "Callback of a target bound too late was called");
    return 0;
}

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);
    const std::unique_ptr<VM_PREFIX> topp{new VM_PREFIX{contextp.get()}};

    // Leave every slot unbound across the first eval()
    topp->eval();
    topp->__Vdpihook_id[0] = 0;
    topp->__Vdpihook_path[0][0] = "a";
    topp->__Vdpihook_path[0][1] = "u";
    topp->__Vdpihook_path[0][2] = "sig";

    while (!contextp->gotFinish()) {
        topp->__Vdpihook_trigger = !topp->__Vdpihook_trigger;
        topp->eval();
        if (!topp->eventsPending()) break;
        contextp->timeInc(1);
    }
    if (!contextp->gotFinish()) {
        vl_fatal(__FILE__, __LINE__, "main", "%Error: Timeout; never got a $finish");
    }
    topp->final();
    return 0;
}
