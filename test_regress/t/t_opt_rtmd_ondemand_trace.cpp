// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include <verilated.h>

#include "TestTrace.h"

#include <memory>

#include VM_PREFIX_INCLUDE

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);
    contextp->traceEverOn(true);
    const std::unique_ptr<VM_PREFIX> topp{new VM_PREFIX{contextp.get()}};

    const std::unique_ptr<VerilatedFstC> tfFstp{new VerilatedFstC};
    const std::unique_ptr<VerilatedSaifC> tfSaifp{new VerilatedSaifC};
    const std::unique_ptr<VerilatedVcdC> tfVcdp{new VerilatedVcdC};
    topp->trace(tfFstp.get(), 99);
    topp->trace(tfSaifp.get(), 99);
    topp->trace(tfVcdp.get(), 99);
    tfFstp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.$VERILATOR_FORMAT");
    tfSaifp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.$VERILATOR_FORMAT");
    tfVcdp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.$VERILATOR_FORMAT");

    topp->clk = 0;
    topp->eval();
    tfFstp->dump(contextp->time());
    tfSaifp->dump(contextp->time());
    tfVcdp->dump(contextp->time());
    // Dump only every 4th cycle, so the values in between are not traced
    for (int cyc = 1; !contextp->gotFinish(); ++cyc) {
        contextp->timeInc(5);
        topp->clk = 1;
        topp->eval();
        contextp->timeInc(5);
        topp->clk = 0;
        topp->eval();
        if (cyc % 4 == 0) {
            tfFstp->dump(contextp->time());
            tfSaifp->dump(contextp->time());
            tfVcdp->dump(contextp->time());
        }
    }

    tfFstp->close();
    tfSaifp->close();
    tfVcdp->close();
    topp->final();
    return 0;
}
