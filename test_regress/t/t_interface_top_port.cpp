// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0
//*************************************************************************

#include "verilated.h"

#if VM_TRACE
#include "verilated_vcd_c.h"
#endif

#include "TestCheck.h"

#include VM_PREFIX_INCLUDE
#if VM_TRACE
#include "Vt_trace_interface_top_port_ifc.h"
#else
#include "Vt_interface_top_port_ifc.h"
#endif

#define CHECK_EQ(got, exp) TEST_CHECK_EQ(static_cast<uint32_t>(got), static_cast<uint32_t>(exp));

int main(int argc, char** argv) {
    Verilated::debug(0);
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->threads(1);
    Verilated::commandArgs(argc, argv);
    const std::unique_ptr<VM_PREFIX> topp{new VM_PREFIX{contextp.get(), ""}};
#if VM_TRACE
    contextp->traceEverOn(true);
    std::unique_ptr<VerilatedVcdC> tfp{new VerilatedVcdC};
    topp->trace(tfp.get(), 99);
    tfp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.vcd");
#endif
    int errors = 0;
    topp->count_data->clk = 0U;
    topp->core_data->clk = 0U;
    auto tick = [&]() {
        topp->count_data->clk = !topp->count_data->clk;
        topp->core_data->clk = !topp->core_data->clk;
        topp->eval();
#if VM_TRACE
        contextp->timeInc(1);
        tfp->dump(contextp->time());
#endif
    };

    topp->count_data->reset = 0U;
    topp->core_data->value = 5U;
    for (int i = 0; i < 10; i++) tick();
    CHECK_EQ(topp->count_data->value, 4U);
    CHECK_EQ(topp->core_data->reset, 0U);

    topp->count_data->reset = 1U;
    topp->core_data->value = 0U;
    tick();
    CHECK_EQ(topp->count_data->value, 0U);
    CHECK_EQ(topp->core_data->reset, 1U);

    topp->count_data->reset = 0U;
    topp->core_data->value = 6U;
    for (int i = 0; i < 15; i++) tick();
    CHECK_EQ(topp->count_data->value, 7U);
    CHECK_EQ(topp->core_data->reset, 0U);
    CHECK_EQ(topp->cyc, 12U);

#if VM_TRACE
    tfp->close();
#endif
    topp->final();
    if (errors) {
        puts("FAIL\n");
        return errors;
    }
    puts("*-* All Finished *-*\n");
    return 0;
}
