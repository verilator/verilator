// DESCRIPTION: Verilator: Verilog Test module, C driver code
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Guillem Cabo
// SPDX-License-Identifier: CC0-1.0

#include "verilated.h"

#include "TestCheck.h"
#include VM_PREFIX_INCLUDE

int errors = 0;

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);
    const std::unique_ptr<VM_PREFIX> topp{new VM_PREFIX{contextp.get()}};
    topp->i = 1;
    for (int c1 = 0; c1 < 2; ++c1) {
        for (int c2 = 0; c2 < 2; ++c2) {
            topp->c1 = c1;
            topp->c2 = c2;
            topp->eval();
            // p is driven when c1 or c2 is set, else it is Z
            TEST_CHECK_EQ(int(topp->p__en), c1 | c2);
            TEST_CHECK_EQ(int(topp->p__out), c1 | c2);
        }
    }
    topp->final();
    if (!errors) printf("*-* All Finished *-*\n");
    return errors ? 10 : 0;
}
