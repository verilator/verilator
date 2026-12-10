// DESCRIPTION: Verilator: Verilog Test
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2003-2020 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

#include "verilatedos.h"
#include VM_PREFIX_INCLUDE
#include "verilated.h"

#include "TestTrace.h"
#include "Vt_trace_two_b.h"

// Compile in place
#include "Vt_trace_two_b__ALL.cpp"

// General headers
#include "verilated.h"

#include "systemc.h"

VM_PREFIX* ap;
Vt_trace_two_b* bp;

int sc_main(int argc, char** argv) {
    Verilated::debug(0);
    Verilated::traceEverOn(true);
    Verilated::commandArgs(argc, argv);

    sc_signal<bool> clk;
    sc_time sim_time(1100, SC_NS);
    srand48(5);
    ap = new VM_PREFIX{"topa"};
    bp = new Vt_trace_two_b{"topb"};
    ap->clk(clk);
    bp->clk(clk);

#ifdef TEST_HDR_TRACE
    std::unique_ptr<VerilatedFstC> tfFstp{new VerilatedFstC};
    std::unique_ptr<VerilatedSaifC> tfSaifp{new VerilatedSaifC};
    std::unique_ptr<VerilatedVcdC> tfVcdp{new VerilatedVcdC};

    sc_core::sc_start(sc_core::SC_ZERO_TIME);
    ap->trace(tfFstp.get(), 99);
    ap->trace(tfSaifp.get(), 99);
    ap->trace(tfVcdp.get(), 99);
    bp->trace(tfFstp.get(), 99);
    bp->trace(tfSaifp.get(), 99);
    bp->trace(tfVcdp.get(), 99);
    tfFstp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.$VERILATOR_FORMAT");
    tfSaifp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.$VERILATOR_FORMAT");
    tfVcdp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.$VERILATOR_FORMAT");
#endif
    {
        clk = false;
        sc_start(10, SC_NS);
    }
    while (sc_time_stamp() < sim_time && !Verilated::gotFinish()) {
        clk = !clk;
        sc_start(5, SC_NS);
    }
    if (!Verilated::gotFinish()) {
        vl_fatal(__FILE__, __LINE__, "main", "%Error: Timeout; never got a $finish");
    }
    ap->final();
    bp->final();
#ifdef TEST_HDR_TRACE
    if (tfFstp) tfFstp->close();
    if (tfSaifp) tfSaifp->close();
    if (tfVcdp) tfVcdp->close();
#endif

    VL_DO_DANGLING(delete ap, ap);
    VL_DO_DANGLING(delete bp, bp);
    return 0;
}
