// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 BRDR LIFE
// SPDX-License-Identifier: CC0-1.0

#include "verilatedos.h"

#include "verilated.h"

#include <memory>
#include VM_PREFIX_INCLUDE
#include VM_PREFIX_ROOT_INCLUDE

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);
    const std::unique_ptr<VM_PREFIX> topp{new VM_PREFIX{"top"}};
    auto& en = topp->rootp->t__DOT__s__VforceEn;
    auto& val = topp->rootp->t__DOT__s__VforceVal;
    auto& pEn = topp->rootp->t__DOT__p__VforceEn;
    auto& pVal = topp->rootp->t__DOT__p__VforceVal;
    topp->clk = false;
    while (contextp->time() < 1000 && !contextp->gotFinish()) {
        topp->clk = !topp->clk;
        topp->eval();
        if (topp->clk) {
            if (topp->cyc == 3) {
                val.__PVT__arr[0] = 0x33;
                val.__PVT__arr[1] = 0x44;
                val.__PVT__flag = 0;
                en = 1;
                pVal = val;
                pEn = 1;
                topp->eval();
            } else if (topp->cyc == 8) {
                en = 0;
                pEn = 0;
                topp->eval();
            } else if (topp->cyc == 14) {
                pEn = 0;
                topp->eval();
            } else if (topp->cyc == 16) {
                pVal.__PVT__arr[0] = 0x65;
                pVal.__PVT__arr[1] = 0x66;
                pVal.__PVT__flag = 1;
                pEn = 1;
                topp->eval();
            }
        }
        contextp->timeInc(5);
    }
    if (!contextp->gotFinish()) vl_fatal(__FILE__, __LINE__, "main", "Missing $finish");
    topp->final();
    return 0;
}
