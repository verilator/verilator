// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Urja Sheth
// SPDX-License-Identifier: CC0-1.0

#include "verilated.h"

#include "Vt_force_dpi_export_nested.h"
#include "svdpi.h"

#include <cstdio>
#include <memory>

#define CHECK_EQ(got, exp) \
    do { \
        if ((got) != (exp)) { \
            std::fprintf(stderr, "%%Error: %s:%d: got=%d exp=%d\n", __FILE__, __LINE__, \
                         static_cast<int>(got), static_cast<int>(exp)); \
            return 1; \
        } \
    } while (0)

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);
    const std::unique_ptr<Vt_force_dpi_export_nested> topp{
        new Vt_force_dpi_export_nested{contextp.get()}};

    const svScope scope = svGetScopeFromName("TOP.t");
    if (!scope) {
        std::fprintf(stderr, "%%Error: %s:%d: DPI scope TOP.t not found\n", __FILE__, __LINE__);
        return 1;
    }
    svSetScope(scope);

    topp->eval();
    CHECK_EQ(topp->x, 0b101);
    CHECK_EQ(topp->y, 0b101);

    svBitVecVal vec = 0b011;
    topp->f(&vec);
    topp->eval();
    CHECK_EQ(topp->x, 0b011);
    CHECK_EQ(topp->y, 0b011);

    std::printf("*-* All Finished *-*\n");
    return 0;
}
