// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: DPI-hook insertion test main
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include VM_PREFIX_INCLUDE
#include "verilated.h"

#include "TestCheck.h"

#include <cstdint>
#include <string>
#include <svdpi.h>
#include <vector>

int errors = 0;

struct Slot {
    std::vector<std::string> path;
    uint32_t mask;
};

// Slot i binds its path with id i. While a fault is active its target reads as value ^ mask.
static const std::vector<Slot> s_slots = {
    {{"mreg"}, 0x80},
    {{"di", "data"}, 0x11},
    {{"oi", "inner", "data"}, 0x22},
    {{"lane[1].gi", "data"}, 0x44},
};

// Faults are active for 12 <= time < 40, which outlasts the clock
static uint32_t fault(int id) {
    return VL_TIME_Q() >= 12 && VL_TIME_Q() < 40 ? s_slots[id].mask : 0;
}

extern "C" char cb8(int id, svBit, const svLogicVecVal* v) {
    return static_cast<char>(v[0].aval ^ fault(id));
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

    // The clock stops at time 25; afterwards only the trigger re-evaluates the hooks
    for (; contextp->time() < 50; contextp->timeInc(1)) {
        if (contextp->time() < 25 && contextp->time() % 5 == 0) topp->clk = !topp->clk;
        topp->__Vdpihook_trigger = !topp->__Vdpihook_trigger;
        topp->eval();
        const bool on = contextp->time() >= 12 && contextp->time() < 40;
        TEST_CHECK_HEX_EQ(uint32_t{topp->o_mod}, topp->o_mod_r ^ (on ? 0x80U : 0U));
        TEST_CHECK_HEX_EQ(uint32_t{topp->o_if}, topp->o_cnt ^ (on ? 0x11U : 0U));
        TEST_CHECK_HEX_EQ(uint32_t{topp->o_nested}, topp->o_cnt ^ (on ? 0x22U : 0U));
        TEST_CHECK_HEX_EQ(uint32_t{topp->o_gen1}, topp->o_cnt ^ (on ? 0x44U : 0U));
        TEST_CHECK_HEX_EQ(topp->o_gen0, topp->o_cnt);
    }
    topp->final();
    return errors ? 10 : 0;
}
