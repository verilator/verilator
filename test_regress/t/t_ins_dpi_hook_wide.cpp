// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: DPI-hook targets wider than 32 bits
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Wilson Snyder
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

// Slot i binds its path with id i. While 20 <= time < 50 its target reads as its value XOR
// the mask, repeated every 64 bits.
static const std::vector<Slot> s_slots = {
    {{"s0", "v"}, 0x0f0f0f0f5a5a5a5a},    {{"s0", "v2"}, 0x3c3c3c3cc3c3c3c3},
    {{"s0", "v33"}, 0x1a5a5a5a5},         {{"s0", "v48"}, 0x96965a5a3c3c},
    {{"s0", "v64"}, 0x7eadbeefcafef00d},  {{"s0", "v65"}, 0x0123456789abcdef},
    {{"s0", "vl"}, 0xfedcba9876543210},   {{"s0", "vb"}, 0x5555aaaa5555aaaa},
    {{"bi", "data"}, 0xa5a50f0fa5a50f0f},
};

static bool active() { return VL_TIME_Q() >= 20 && VL_TIME_Q() < 50; }
static uint64_t faulted(int id, uint64_t value) {
    return active() ? value ^ s_slots[id].mask : value;
}
// Mask of 32-bit word i of a wide target. Bits above the target width are ignored.
static uint32_t wordMask(int id, int i) {
    const uint64_t mask = active() ? s_slots[id].mask : 0;
    return static_cast<uint32_t>(i % 2 ? mask >> 32 : mask);
}
static void faultedWide(int id, int width, svLogicVecVal* resultp, const svLogicVecVal* valuep) {
    for (int i = 0; 32 * i < width; ++i) {
        resultp[i].aval = valuep[i].aval ^ wordMask(id, i);
        resultp[i].bval = valuep[i].bval;
    }
}

extern "C" long long cb33(int id, svBit, const svLogicVecVal* v) {
    return static_cast<long long>(
        faulted(id, v[0].aval | (static_cast<uint64_t>(v[1].aval) << 32)));
}
extern "C" long long cb48(int id, svBit, const svLogicVecVal* v) {
    return static_cast<long long>(
        faulted(id, v[0].aval | (static_cast<uint64_t>(v[1].aval) << 32)));
}
extern "C" long long cb_q64(int id, svBit, long long v) {
    return static_cast<long long>(faulted(id, static_cast<uint64_t>(v)));
}
extern "C" void cb65(svLogicVecVal* r, int id, svBit, const svLogicVecVal* v) {
    faultedWide(id, 65, r, v);
}
extern "C" void cb71(svLogicVecVal* r, int id, svBit, const svLogicVecVal* v) {
    faultedWide(id, 71, r, v);
}
extern "C" void cb100(svLogicVecVal* r, int id, svBit, const svLogicVecVal* v) {
    faultedWide(id, 100, r, v);
}
extern "C" void cb100b(svBitVecVal* r, int id, svBit, const svBitVecVal* v) {
    for (int i = 0; 32 * i < 100; ++i) r[i] = v[i] ^ wordMask(id, i);
}
extern "C" void cb128(svLogicVecVal* r, int id, svBit, const svLogicVecVal* v) {
    faultedWide(id, 128, r, v);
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
