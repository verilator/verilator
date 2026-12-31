// DESCRIPTION: Verilator: Verilog Test driver/expect definition
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include "Vt_inst_port_complex_top.h"
#include "verilated.h"
#include "verilated_vcd_c.h"

#include <memory>

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);
    contextp->traceEverOn(true);
    const std::unique_ptr<Vt_inst_port_complex_top> topp{
        new Vt_inst_port_complex_top{contextp.get()}};
    const std::unique_ptr<VerilatedVcdC> tfp{new VerilatedVcdC};
    topp->trace(tfp.get(), 99);
    tfp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.vcd");

    // External top-level port names (a, y, p) must be exposed directly on the model
    topp->a = 0xA;
    topp->p = 0x3;
    topp->eval();
    tfp->dump(1);
    if (topp->y != (0xA ^ 0x5)) {
        VL_PRINTF("%%Error: got y=%x exp=%x\n", topp->y, (0xA ^ 0x5));
        return 1;
    }

    topp->a = 0x6;
    topp->p = 0x9;
    topp->eval();
    tfp->dump(2);
    if (topp->y != (0x6 ^ 0x5)) {
        VL_PRINTF("%%Error: got y=%x exp=%x\n", topp->y, (0x6 ^ 0x5));
        return 1;
    }

    tfp->close();
    topp->final();
    VL_PRINTF("*-* All Finished *-*\n");
    return 0;
}
