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
    topp->d = 0x5d;
    for (int c = 0; c < 2; ++c) {
        for (int en = 0; en < 4; ++en) {
            topp->c = c;
            topp->en = en;
            topp->eval();
            TEST_CHECK_EQ(int(topp->od__en), c);
            TEST_CHECK_EQ(int(topp->od), 0);
            const int busEn = ((en & 1) ? 0x07 : 0) | ((en & 2) ? 0x78 : 0);
            TEST_CHECK_EQ(int(topp->bus__en), busEn);
            TEST_CHECK_EQ(int(topp->bus), 0x5d & busEn);
            TEST_CHECK_EQ(int(topp->sub_o__en), en & 1);
            TEST_CHECK_EQ(int(topp->sub_o), en & 1);
            TEST_CHECK_EQ(int(topp->plain), 1);
        }
    }
    topp->final();
    if (!errors) printf("*-* All Finished *-*\n");
    return errors ? 10 : 0;
}
