// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: Verilog Multiple Model Test Module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0
//

#include "verilated.h"

#include VM_PREFIX_INCLUDE

#include <memory>

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->debug(0);
    contextp->commandArgs(argc, argv);

    const std::unique_ptr<VM_PREFIX> topap{new VM_PREFIX{contextp.get(), "topa"}};
    const std::unique_ptr<VM_PREFIX> topbp{new VM_PREFIX{contextp.get(), "topb"}};

    topap->done = 0;
    topbp->done = 0;
    topap->eval();
    topbp->eval();

    // The program in the first model completes, the second model's has not
    topap->done = 1;
    topap->eval();
    if (contextp->gotFinish())
        vl_fatal(__FILE__, __LINE__, "main", "Finished before all programs");

    // The last program, in the second model, completes
    topbp->done = 1;
    topbp->eval();
    if (!contextp->gotFinish()) vl_fatal(__FILE__, __LINE__, "main", "Never finished");

    topap->final();
    topbp->final();
    return 0;
}
