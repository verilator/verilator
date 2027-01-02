// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: DPI-hooks in generate blocks and in several instances of one module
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
// The slots with an empty path stay unbound, and their callback must never be called.
static const std::vector<Slot> s_slots = {
    {{"lane[0].cnt"}, 0x5a},
    {{"lanx[0].cnt"}, 0x3c},
    {{"outer[0].inner[1].cnt"}, 0x96},
    {{"lana[1].cnt"}, 0xa5},
    {{"gi", "g_en.cnt"}, 0x69},
    {{"gi", "cnt"}, 0xc3},
    {{"gi", "genblk5.u", "r"}, 0x0f},
    {{"gi", "genblk6.nb.w"}, 0xf0},
    {{"lcell[0].u", "mid"}, 0x33},
    {{"lagg[1].gp"}, 0xc33c},
    {{"lif[0].bi", "data"}, 0x55},
    {{"lif[1].barr[1]", "data"}, 0xaa},
    {{"s0", "v"}, 0x11},
    {{"s1", "v"}, 0x22},
    {{"ia", "va"}, 0x44},
    {{"ib", "vb"}, 0x88},
    {{"u", "u", "sig"}, 0x5a},
    {{"v", "u", "sig"}, 0xa5},
    {{}, 0},
    {{}, 0},
    {{}, 0},
};

static uint64_t faulted(int id, uint64_t value) {
    const bool active = VL_TIME_Q() >= 20 && VL_TIME_Q() < 50;
    return active ? value ^ s_slots[id].mask : value;
}

extern "C" char cb8(int id, svBit, const svLogicVecVal* v) {
    return static_cast<char>(faulted(id, v[0].aval));
}
extern "C" short cb16(int id, svBit, const svLogicVecVal* v) {
    return static_cast<short>(faulted(id, v[0].aval));
}
extern "C" char cb_unbound(int, svBit, const svLogicVecVal*) {
    vl_fatal(__FILE__, __LINE__, "cb_unbound", "Callback of an unbound target was called");
    return 0;
}
extern "C" short cb_unbound16(int, svBit, const svLogicVecVal*) {
    vl_fatal(__FILE__, __LINE__, "cb_unbound16", "Callback of an unbound target was called");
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
