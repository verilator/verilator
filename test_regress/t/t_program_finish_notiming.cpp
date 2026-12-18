// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: Verilog Test Module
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

    const std::unique_ptr<VM_PREFIX> topp{new VM_PREFIX{contextp.get(), "top"}};

    // The program's initial completes in the first evaluation, which ends the simulation
    if (contextp->gotFinish()) vl_fatal(__FILE__, __LINE__, "main", "Finished before eval");
    topp->eval();
    if (!contextp->gotFinish()) vl_fatal(__FILE__, __LINE__, "main", "Never finished");

    topp->final();
    return 0;
}
