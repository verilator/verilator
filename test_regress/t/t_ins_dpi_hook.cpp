// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: DPI-hook insertion test main
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include VM_PREFIX_INCLUDE
#include "verilated.h"
#include "verilated_vcd_c.h"

#include <cstdint>
#include <string>
#include <svdpi.h>
#include <vector>

struct Slot {
    std::vector<std::string> path;
    uint64_t mask;
};

// Slot i binds its path with id i. While a fault is active its target reads as value ^ mask.
static const std::vector<Slot> s_slots = {
    {{"a1", "b1", "out"}, 0x5a},
    {{"a2", "out"}, 0x3c},
};

static bool active() {
    const uint64_t t = VL_TIME_Q();
    return t < 5 || (t >= 30 && t < 40);
}

extern "C" char cb8(int id, svBit, const svLogicVecVal* v) {
    return static_cast<char>(active() ? v[0].aval ^ s_slots[id].mask : v[0].aval);
}

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);
    contextp->traceEverOn(true);
    const std::unique_ptr<VM_PREFIX> topp{new VM_PREFIX{contextp.get()}};
    const std::unique_ptr<VerilatedVcdC> tfp{new VerilatedVcdC};
    topp->trace(tfp.get(), 99);
    tfp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.vcd");

    for (size_t i = 0; i < s_slots.size(); ++i) {
        topp->__Vdpihook_id[i] = static_cast<int>(i);
        for (size_t j = 0; j < s_slots[i].path.size(); ++j) {
            topp->__Vdpihook_path[i][j] = s_slots[i].path[j];
        }
    }

    while (!contextp->gotFinish()) {
        topp->__Vdpihook_trigger = !topp->__Vdpihook_trigger;
        topp->eval();
        tfp->dump(contextp->time());
        if (!topp->eventsPending()) break;
        contextp->timeInc(1);
    }
    if (!contextp->gotFinish()) {
        vl_fatal(__FILE__, __LINE__, "main", "%Error: Timeout; never got a $finish");
    }
    topp->final();
    tfp->close();
    return 0;
}
