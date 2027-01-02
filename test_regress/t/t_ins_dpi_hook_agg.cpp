// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: DPI-hooks on struct members, array elements and whole aggregates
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
    {{"sm1.a"}, 0x55},       {{"sm2.a"}, 0x2a},     {{"sm2.b"}, 0x1234},
    {{"sm3"}, 0x2a1234},     {{"nb[1].a"}, 0x5},    {{"box.arr[1]"}, 0xe7},
    {{"cs.d"}, 0x0f},        {{"pu.hi"}, 0x3c},     {{"m2"}, 0x010203040506},
    {{"mx"}, 0xab12},        {{"rf[2]"}, 0x8c},     {{"aos"}, 0x01020304},
    {{"u", "mem[1]"}, 0x5a}, {{"u", "s.b"}, 0xa5},  {{"u", "p"}, 0xc33c},
    {{"u", "w"}, 0x9612},    {{"mem"}, 0x01020304}, {{"se", "mem[2]"}, 0x33},
    {{"up[5]"}, 0x5a},       {{"dn[6]"}, 0x3c},
};

static uint64_t faulted(int id, uint64_t value) {
    const bool active = VL_TIME_Q() >= 20 && VL_TIME_Q() < 50;
    return active ? value ^ s_slots[id].mask : value;
}

extern "C" char cb3(int id, svBit, const svLogicVecVal* v) {
    return static_cast<char>(faulted(id, v[0].aval));
}
extern "C" char cb7(int id, svBit, const svLogicVecVal* v) {
    return static_cast<char>(faulted(id, v[0].aval));
}
extern "C" char cb8(int id, svBit, const svLogicVecVal* v) {
    return static_cast<char>(faulted(id, v[0].aval));
}
extern "C" short cb15(int id, svBit, const svLogicVecVal* v) {
    return static_cast<short>(faulted(id, v[0].aval));
}
extern "C" short cb16(int id, svBit, const svLogicVecVal* v) {
    return static_cast<short>(faulted(id, v[0].aval));
}
extern "C" int cb22(int id, svBit, const svLogicVecVal* v) {
    return static_cast<int>(faulted(id, v[0].aval));
}
extern "C" int cb32(int id, svBit, const svLogicVecVal* v) {
    return static_cast<int>(faulted(id, v[0].aval));
}
extern "C" long long cb48(int id, svBit, const svLogicVecVal* v) {
    return static_cast<long long>(
        faulted(id, v[0].aval | (static_cast<uint64_t>(v[1].aval) << 32)));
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
