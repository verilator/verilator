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

unsigned long long main_time = 0;
double sc_time_stamp() { return (double)main_time; }

int main(int argc, char** argv) {
    Verilated::debug(0);
    Verilated::traceEverOn(true);
    Verilated::commandArgs(argc, argv);

    std::unique_ptr<VM_PREFIX> top{new VM_PREFIX{"top"}};

    std::unique_ptr<VerilatedFstC> tfFstp{new VerilatedFstC};
    std::unique_ptr<VerilatedSaifC> tfSaifp{new VerilatedSaifC};
    std::unique_ptr<VerilatedVcdC> tfVcdp{new VerilatedVcdC};

    tfFstp->dumpvars(1, "top.t.cyc");
    tfSaifp->dumpvars(1, "top.t.cyc");
    tfVcdp->dumpvars(1, "top.t.cyc");
    top->trace(tfFstp.get(), 99);
    top->trace(tfSaifp.get(), 99);
    top->trace(tfVcdp.get(), 99);
    tfFstp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.$VERILATOR_FORMAT");
    tfSaifp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.$VERILATOR_FORMAT");
    tfVcdp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.$VERILATOR_FORMAT");

    top->clk = 0;

    while (main_time <= 20) {
        top->eval();
        tfFstp->dump((unsigned int)(main_time));
        tfSaifp->dump((unsigned int)(main_time));
        tfVcdp->dump((unsigned int)(main_time));
        ++main_time;
        top->clk = !top->clk;
    }
    tfFstp->close();
    tfSaifp->close();
    tfVcdp->close();
    top->final();
    tfFstp.reset();
    tfSaifp.reset();
    tfVcdp.reset();
    top.reset();
    printf("*-* All Finished *-*\n");
    return 0;
}
