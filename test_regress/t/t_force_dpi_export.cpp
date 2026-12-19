// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Urjasheth20
// SPDX-License-Identifier: CC0-1.0

#include "Vt_force_dpi_export.h"
#include "svdpi.h"
#include "verilated.h"

#include <cstdio>
#include <memory>

#define CHECK_EQ(got, exp)                                                                         \
    do {                                                                                           \
        if ((got) != (exp)) {                                                                      \
            std::fprintf(stderr, "%%Error: %s:%d: got=%d exp=%d\n", __FILE__, __LINE__,            \
                         static_cast<int>(got), static_cast<int>(exp));                            \
            return 1;                                                                              \
        }                                                                                          \
    } while (0)

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);
    const std::unique_ptr<Vt_force_dpi_export> topp{new Vt_force_dpi_export{contextp.get()}};

    const svScope scope = svGetScopeFromName("TOP.t");
    if (!scope) {
        std::fprintf(stderr, "%%Error: %s:%d: DPI scope TOP.t not found\n", __FILE__, __LINE__);
        return 1;
    }
    svSetScope(scope);

    topp->set_a = 1;
    topp->eval();
    CHECK_EQ(topp->a, 1);
    CHECK_EQ(topp->x, 0);

    topp->set_force(1);
    topp->eval();
    CHECK_EQ(topp->x, 1);

    topp->set_force(0);
    topp->eval();
    CHECK_EQ(topp->x, 0);

    topp->set_force(1);
    topp->eval();
    CHECK_EQ(topp->x, 1);

    topp->release_force();
    topp->eval();
    CHECK_EQ(topp->x, 0);

    topp->set_assign(1);
    topp->eval();
    CHECK_EQ(topp->y_out, 1);

    topp->set_assign(0);
    topp->eval();
    CHECK_EQ(topp->y_out, 0);

    std::printf("*-* All Finished *-*\n");
    return 0;
}
