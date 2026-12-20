// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Urja Sheth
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

    svBitVecVal vec = 0;

    topp->set_a = 1;
    topp->eval();
    CHECK_EQ(topp->a, 1);
    CHECK_EQ(topp->x, 0b101);
    CHECK_EQ(topp->z, 0b101);

    // Force values distinct from driver 3'b101
    vec = 0b011;
    topp->set_force(&vec);
    topp->eval();
    CHECK_EQ(topp->x, 0b011);

    vec = 0b000;
    topp->set_force(&vec);
    topp->eval();
    CHECK_EQ(topp->x, 0b000);

    vec = 0b110;
    topp->set_force(&vec);
    topp->eval();
    CHECK_EQ(topp->x, 0b110);

    // Mixed force RHS must keep following module-level operand `a`
    vec = 0b011;
    topp->set_force_mix(&vec);
    topp->eval();
    CHECK_EQ(topp->z, 0b011);

    topp->set_a = 0;
    topp->eval();
    CHECK_EQ(topp->z, 0b000);

    topp->set_a = 1;
    topp->eval();
    CHECK_EQ(topp->z, 0b011);

    topp->release_forces();
    topp->eval();
    CHECK_EQ(topp->x, 0b101);
    CHECK_EQ(topp->z, 0b101);

    // Mixed procedural assign RHS must keep following module-level operand `a`
    topp->set_assign(1);
    topp->eval();
    CHECK_EQ(topp->y_out, 1);

    topp->set_a = 0;
    topp->eval();
    CHECK_EQ(topp->y_out, 0);

    topp->set_a = 1;
    topp->eval();
    CHECK_EQ(topp->y_out, 1);

    topp->set_assign(0);
    topp->eval();
    CHECK_EQ(topp->y_out, 0);

    // Ordinary SystemVerilog function cases
    topp->ni_trig = 0;
    topp->ni_fval = 0b010;
    topp->ni_aval = 1;
    topp->eval();
    topp->ni_trig = 1;
    topp->eval();
    CHECK_EQ(topp->ni_x_out, 0b010);
    CHECK_EQ(topp->ni_y_out, 1);

    topp->ni_trig = 0;
    topp->ni_fval = 0b110;
    topp->ni_aval = 0;
    topp->eval();
    topp->ni_trig = 1;
    topp->eval();
    CHECK_EQ(topp->ni_x_out, 0b110);
    CHECK_EQ(topp->ni_y_out, 0);
    // Repeated function-local RHS operand
     svBitVecVal repeat_value = 0b100;
     topp->set_force_repeat(&repeat_value);
     topp->eval();
     CHECK_EQ(topp->x, 0b110);

     repeat_value = 0b010;
     topp->set_force_repeat(&repeat_value);
     topp->eval();
     CHECK_EQ(topp->x, 0b011);
     // Force in a callee of a DPI export
     vec = 0b011;
     topp->set_force_nested(&vec);
     topp->eval();
     CHECK_EQ(topp->xn, 0b011);

     // Forceable variable forced with a function-local RHS
     vec = 0b010;
     topp->set_force_forceable(&vec);
     topp->eval();
     CHECK_EQ(topp->xf, 0b010);

     vec = 0b110;
     topp->set_force_static(&vec);
     topp->eval();
     CHECK_EQ(topp->xs, 0b110);

     vec = 0b01;  // forces xp[2:1]; xp[0] keeps its driver value of 1
     topp->set_force_part(&vec);
     topp->eval();
     CHECK_EQ(topp->xp, 0b011);

     vec = 0b001;
     topp->set_force_chain(&vec);
     topp->eval();
     CHECK_EQ(topp->xc, 0b001);

     topp->set_force_const();
     topp->eval();
     CHECK_EQ(topp->xk, 0b011);

     topp->release_forces();
     topp->eval();
     CHECK_EQ(topp->x, 0b101);
     CHECK_EQ(topp->xn, 0b101);
     CHECK_EQ(topp->xf, 0b101);
     CHECK_EQ(topp->xs, 0b101);
     CHECK_EQ(topp->xp, 0b101);
     CHECK_EQ(topp->xc, 0b101);
     CHECK_EQ(topp->xk, 0b101);
     std::printf("*-* All Finished *-*\n");
    return 0;
}
