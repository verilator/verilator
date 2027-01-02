// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: DPI-hooks on targets with various drivers and next to clock leaves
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
static const std::vector<Slot> s_slots = {
    {{"u", "q_reg"}, 0x5a},  {{"u", "q_self"}, 0x3c}, {{"u", "q_arst"}, 0x96},
    {{"u", "q_task"}, 0xa5}, {{"u", "q_none"}, 0x69}, {{"s", "o"}, 0x33},
    {{"m", "oa"}, 0x0f},     {{"m", "ob"}, 0xf0},     {{"sb", "o"}, 0xb},
    {{"clks[1]"}, 0x1},      {{"p.b"}, 0x55},         {{"s2.in.x"}, 0xc3},
    {{"s3.arr[1].x"}, 0x3c},
};

static uint64_t faulted(int id, uint64_t value) {
    const bool active = VL_TIME_Q() >= 20 && VL_TIME_Q() < 50;
    return active ? value ^ s_slots[id].mask : value;
}

extern "C" svBit cb1(int id, svBit, svLogic v) { return static_cast<svBit>(faulted(id, v) & 1); }
extern "C" char cb4(int id, svBit, const svLogicVecVal* v) {
    return static_cast<char>(faulted(id, v[0].aval));
}
extern "C" char cb7(int id, svBit, const svLogicVecVal* v) {
    return static_cast<char>(faulted(id, v[0].aval));
}
extern "C" char cb8(int id, svBit, const svLogicVecVal* v) {
    return static_cast<char>(faulted(id, v[0].aval));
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
