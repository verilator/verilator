// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: DPI-hook binding, shared callbacks and generated names
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include VM_PREFIX_INCLUDE
#include "verilated.h"

#include <cstdint>
#include <string>
#include <svdpi.h>
#include <vector>

struct Slot {
    std::vector<std::string> path;
    uint64_t mask;
};

// Slot i binds its path with id i. While 20 <= time < 50 its target reads as value ^ mask.
// The first two paths match nothing, so their targets stay inactive.
static const std::vector<Slot> s_slots = {
    {{"s9", "v"}, 0},     {{"s2", "vv"}, 0},     {{"u_v", "t"}, 0x5a},   {{"u_s", "t"}, 0x3c},
    {{"u_e", "t"}, 0x96}, {{"u_i", "t"}, 0x5a5}, {{"u_ie", "t"}, 0x3c3}, {{"mem[2]"}, 0x11},
    {{"mem_2"}, 0x22},    {{"g[0].x"}, 0x33},    {{"x_g_0"}, 0x44},
};

static uint64_t faulted(int id, uint64_t value) {
    const bool active = VL_TIME_Q() >= 20 && VL_TIME_Q() < 50;
    return active ? value ^ s_slots[id].mask : value;
}

extern "C" char cb8(int id, svBit, const svLogicVecVal* v) {
    return static_cast<char>(faulted(id, v[0].aval));
}
extern "C" int cb_int(int id, svBit, int v) {
    return static_cast<int>(faulted(id, static_cast<uint32_t>(v)));
}
extern "C" char cb_unbound(int, svBit, const svLogicVecVal*) {
    vl_fatal(__FILE__, __LINE__, "cb_unbound", "Callback of an inactive target was called");
    return 0;
}

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);
    const std::unique_ptr<VM_PREFIX> topp{new VM_PREFIX{contextp.get()}};

    for (size_t i = 0; i < s_slots.size(); ++i) {
        topp->__Vdpihook_id[i] = static_cast<int>(i);
        for (size_t j = 0; j < s_slots[i].path.size(); ++j) {
            topp->__Vdpihook_path[i][j] = s_slots[i].path[j];
        }
    }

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
