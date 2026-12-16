// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: Verilog Deleted Model Test Module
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

    {
        // Deleting a model before it evaluates does not hold off the end of simulation
        const std::unique_ptr<VM_PREFIX> topup{new VM_PREFIX{contextp.get(), "topu"}};
    }
    {
        // Deleting a model with a program thread still waiting does not end the simulation
        const std::unique_ptr<VM_PREFIX> topap{new VM_PREFIX{contextp.get(), "topa"}};
        topap->done = 0;
        topap->hold = 0;
        topap->eval();
    }
    {
        // Deleting a model with a program thread waiting forever does not end the simulation
        const std::unique_ptr<VM_PREFIX> topfp{new VM_PREFIX{contextp.get(), "topf"}};
        topfp->done = 0;
        topfp->hold = 1;
        topfp->eval();
    }
    if (contextp->gotFinish()) vl_fatal(__FILE__, __LINE__, "main", "Finished on delete");

    // A later model on the context is not held off by the deleted one
    const std::unique_ptr<VM_PREFIX> topbp{new VM_PREFIX{contextp.get(), "topb"}};
    topbp->done = 0;
    topbp->hold = 0;
    topbp->eval();
    topbp->done = 1;
    topbp->eval();
    if (!contextp->gotFinish()) vl_fatal(__FILE__, __LINE__, "main", "Never finished");

    topbp->final();
    return 0;
}
