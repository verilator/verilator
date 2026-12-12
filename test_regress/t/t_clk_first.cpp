// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2020 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include VM_PREFIX_INCLUDE

int main(int argc, char** argv) {
    std::unique_ptr<VM_PREFIX> topp;
    const uint64_t sim_time = 1100;
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);

    contextp->debug(0);
    srand48(5);
    topp.reset(new VM_PREFIX{"top"});

    topp->eval();
    {
        topp->fastclk = false;
        topp->clk = false;
        contextp->timeInc(10);
    }

    while ((contextp->time() < sim_time) && !contextp->gotFinish()) {
        topp->fastclk = !topp->fastclk;
        topp->clk = !topp->clk;
        topp->eval();
        contextp->timeInc(1);
        topp->fastclk = !topp->fastclk;
        topp->eval();
        contextp->timeInc(1);
        topp->fastclk = !topp->fastclk;
        topp->eval();
        contextp->timeInc(1);
        topp->fastclk = !topp->fastclk;
        topp->eval();
        contextp->timeInc(1);
        topp->fastclk = !topp->fastclk;
        topp->eval();
        contextp->timeInc(1);
    }
    if (!contextp->gotFinish()) {
        vl_fatal(__FILE__, __LINE__, "main", "%Error: Timeout; never got a $finish");
    }
    topp->final();

    topp.reset();
    return 0;
}
