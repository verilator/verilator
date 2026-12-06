// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2008 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include <verilated.h>

#include "TestTrace.h"

#include <memory>

#include VM_PREFIX_INCLUDE

#include "TestCheck.h"

int errors = 0;

unsigned long long main_time = 0;
double sc_time_stamp() { return (double)main_time; }

const char* trace_name() {
    static char name[1000];
    VL_SNPRINTF(name, 1000, VL_STRINGIFY(TEST_OBJ_DIR) "/simx.part_%04d.$VERILATOR_FORMAT",
                (int)main_time);
    return name;
}

int main(int argc, char** argv) {
    Verilated::debug(0);
    Verilated::traceEverOn(true);
    Verilated::commandArgs(argc, argv);

    std::unique_ptr<VM_PREFIX> top{new VM_PREFIX{"top"}};

    std::unique_ptr<VerilatedFstC> tfFstp{new VerilatedFstC};
    std::unique_ptr<VerilatedSaifC> tfSaifp{new VerilatedSaifC};
    std::unique_ptr<VerilatedVcdC> tfVcdp{new VerilatedVcdC};

    top->trace(tfFstp.get(), 99);
    top->trace(tfSaifp.get(), 99);
    top->trace(tfVcdp.get(), 99);

    // Test for traceCapable - randomly-ish selected this test
    TEST_CHECK_EQ(top->traceCapable, true);

    tfFstp->open(trace_name());
    tfSaifp->open(trace_name());
    tfVcdp->open(trace_name());

    top->clk = 0;

    while (main_time < 190) {  // Creates 2 files
        top->clk = !top->clk;
        top->eval();

        if ((main_time % 100) == 0) {
#if defined(TRACE_OPENNEXT)
            // Not supported: tfFstp->openNext(true);
            // Not supported: tfSaifp->openNext(true);
            tfVcdp->openNext(true);
#elif defined(TRACE_REOPEN)
            tfFstp->close();
            tfSaifp->close();
            tfVcdp->close();
            tfFstp->open(trace_name());
            tfSaifp->open(trace_name());
            tfVcdp->open(trace_name());
#elif defined(TRACE_RENEW)
            tfFstp->close();
            tfSaifp->close();
            tfVcdp->close();

            tfFstp.reset(new VerilatedFstC);
            tfSaifp.reset(new VerilatedSaifC);
            tfVcdp.reset(new VerilatedVcdC);

            top->trace(tfFstp.get(), 99);
            top->trace(tfSaifp.get(), 99);
            top->trace(tfVcdp.get(), 99);
            tfFstp->open(trace_name());
            tfSaifp->open(trace_name());
            tfVcdp->open(trace_name());
#else
#error "Unknown test"
#endif
        }
        tfFstp->dump((unsigned int)(main_time));
        tfSaifp->dump((unsigned int)(main_time));
        tfVcdp->dump((unsigned int)(main_time));
        ++main_time;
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
    return errors;
}
