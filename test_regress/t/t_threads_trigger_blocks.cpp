// DESCRIPTION: Verilator: Check clock domains across word and block boundaries
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include "verilated.h"
#include VM_PREFIX_INCLUDE

#include <array>
#include <cstdio>

int main(int argc, char** argv) {
    constexpr unsigned LANES = 193;
    VerilatedContext context;
    context.commandArgs(argc, argv);
    context.threads(2);
    VM_PREFIX model{&context};
    std::array<bool, LANES> clocks{};
    std::array<IData, LANES> value{};
    std::array<IData, LANES> delayed{};
    std::array<IData, LANES> falling{};
    for (unsigned word = 0; word < VL_WORDS_I(LANES); ++word) model.clocks[word] = 0;
    model.data = 0;
    model.eval();
    IData random = 0x12345678U;
    for (unsigned cycle = 0; cycle < 1400; ++cycle) {
        random ^= random << 13;
        random ^= random >> 17;
        random ^= random << 5;
        model.data = random & 0x7fffffffU;
        for (unsigned i = 0; i < LANES; ++i) {
            bool next = clocks[i];
            if (cycle < 2 * LANES) {
                // Exercise both edges of every clock with all other clocks inactive.
                next = i == cycle / 2 && !(cycle & 1U);
            } else {
                switch (cycle % 7) {
                case 0: break;  // Data changes alone must not update clocked state.
                case 1: next = !next; break;
                case 2: next ^= (i == cycle % LANES); break;
                case 3: next ^= (i % 3 == cycle % 3); break;
                case 4: next ^= (i == 63 || i == 64 || i == 127 || i == 128 || i >= 191); break;
                case 5: next ^= ((random >> (i % 31)) & 1U); break;
                case 6: next = false; break;
                }
            }
            if (next && !clocks[i]) {
                delayed[i] = value[i];
                value[i] = model.data ^ i;
            } else if (!next && clocks[i]) {
                falling[i] = value[i] ^ model.data;
            }
            clocks[i] = next;
            const IData mask = IData{1} << (i % VL_IDATASIZE);
            model.clocks[i / VL_IDATASIZE]
                = (model.clocks[i / VL_IDATASIZE] & ~mask) | (next ? mask : 0U);
        }
        model.eval();
        for (unsigned i = 0; i < LANES; ++i) {
            if (model.value[i] != value[i] || model.delayed[i] != delayed[i]
                || model.falling[i] != falling[i]) {
                VL_FATAL_MT(__FILE__, __LINE__, "", "Clock-domain state mismatch");
            }
        }
        // Repeated evaluations without an event must retain every lane's value.
        model.eval();
        for (unsigned i = 0; i < LANES; ++i) {
            if (model.value[i] != value[i] || model.delayed[i] != delayed[i]
                || model.falling[i] != falling[i]) {
                VL_FATAL_MT(__FILE__, __LINE__, "", "Inactive evaluation changed state");
            }
        }
    }
    model.final();
    std::puts("*-* All Finished *-*");
    return 0;
}
