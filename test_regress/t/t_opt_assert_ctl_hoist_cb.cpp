// -*- mode: C++; c-file-style: "cc-mode" -*-
// DESCRIPTION: Verilator: Callback mutation test for assertion control hoisting
//*************************************************************************
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Andy Tomlin
// SPDX-License-Identifier: CC0-1.0
//
//*************************************************************************

#include VM_PREFIX_INCLUDE

#include "verilated.h"

#include <cstdarg>
#include <cstdio>
#include <memory>

// This requires the above. Comment prevents clang-format moving it
#include "TestCheck.h"

int errors = 0;

namespace {

// IEEE 1800-2023 Table 20-5 control_type, applied to all assertion and directive types
constexpr uint32_t ASSERT_CTL_FAIL_ON_TYPE = 8;
constexpr uint32_t ASSERT_CTL_FAIL_OFF_TYPE = 9;
constexpr VerilatedAssertType_t ALL_TYPES = 0xff;
constexpr VerilatedAssertDirectiveType_t ALL_DIRECTIVES = 0x7;

struct FlushState final {
    VerilatedContext* contextp = nullptr;
    bool armed = false;
    bool failOff = false;  // Apply FailOff instead of assertOn(false)
    int mutateOnCall = 1;  // Mutate on this call; earlier calls clear gotFinish so $stop re-runs
    int calls = 0;
};

void flushDisableAsserts(void* datap) {
    FlushState* const statep = static_cast<FlushState*>(datap);
    if (!statep->armed) return;
    ++statep->calls;
    if (statep->calls < statep->mutateOnCall) {
        statep->contextp->gotFinish(false);
        return;
    }
    if (statep->failOff) {
        statep->contextp->assertCtl(ASSERT_CTL_FAIL_OFF_TYPE, ALL_TYPES, ALL_DIRECTIVES);
    } else {
        statep->contextp->assertOn(false);
    }
}

void resetAsserts(VerilatedContext& context) {
    context.assertOn(true);
    context.assertCtl(ASSERT_CTL_FAIL_ON_TYPE, ALL_TYPES, ALL_DIRECTIVES);
    context.gotError(false);
    context.gotFinish(false);
}

struct TimeState final {
    bool armed = false;
    bool assertOn = false;  // Assertion enable to apply
    int calls = 0;
};
TimeState s_timeState;

#ifdef T_OPT_ASSERT_CTL_HOIST_PRINTF
struct PrintfState final {
    bool armed = false;
    bool failOff = false;  // Apply FailOff instead of assertOn(false)
    int calls = 0;
};
PrintfState s_printfState;
#endif

void tick(VM_PREFIX* topp, uint8_t mode, uint8_t a, uint8_t b) {
    topp->mode = mode;
    topp->en2 = (mode == 2);
    topp->a = a;
    topp->b = b;
    topp->clk = 0;
    topp->eval();
    topp->clk = 1;
    topp->eval();
}

}  // namespace

extern "C" void dpi_disable_asserts() { Verilated::threadContextp()->assertOn(false); }

// Time callback, used as the context time is never set
double sc_time_stamp() {
    if (s_timeState.armed) {
        ++s_timeState.calls;
        Verilated::threadContextp()->assertOn(s_timeState.assertOn);
    }
    return 0;
}

#ifdef T_OPT_ASSERT_CTL_HOIST_PRINTF
// User print hook (see t_opt_assert_ctl_hoist_printf.h); turns assertions off when armed
int t_opt_assert_ctl_hoist_printf(const char* formatp, ...) {
    va_list ap;
    va_start(ap, formatp);
    const int ret = std::vprintf(formatp, ap);
    va_end(ap);
    if (s_printfState.armed) {
        ++s_printfState.calls;
        if (s_printfState.failOff) {
            Verilated::threadContextp()->assertCtl(ASSERT_CTL_FAIL_OFF_TYPE, ALL_TYPES,
                                                   ALL_DIRECTIVES);
        } else {
            Verilated::threadContextp()->assertOn(false);
        }
    }
    return ret;
}
#endif

int main(int argc, char** argv) {
#ifdef TEST_EXPECT_AUTOFLUSH
    constexpr bool expectAutoflush = true;
#else
    constexpr bool expectAutoflush = false;
#endif

    VerilatedContext context;
    Verilated::threadContextp(&context);
    context.commandArgs(argc, argv);
    context.fatalOnError(false);

    FlushState flushState;
    flushState.contextp = &context;
    Verilated::addFlushCb(flushDisableAsserts, &flushState);

    std::unique_ptr<VM_PREFIX> topp{new VM_PREFIX{&context}};
    tick(topp.get(), 0, 0, 0);

    // Mode 1: $fflush callback disables assertions between two assertions.
    context.assertOn(true);
    flushState.calls = 0;
    flushState.armed = true;
    tick(topp.get(), 1, 0xff, 0xff);
    flushState.armed = false;
    TEST_CHECK_NE(flushState.calls, 0);
    TEST_CHECK_EQ(topp->fail_fflush, 1);

    // Mode 2: a failing assertion's $stop (not fatal) runs the flush callback, which turns
    // assertions off before the second assertion.
    context.assertOn(true);
    context.gotError(false);
    context.gotFinish(false);
    flushState.calls = 0;
    flushState.armed = true;
    tick(topp.get(), 2, 0xff, 0xff);
    flushState.armed = false;
    TEST_CHECK_NE(flushState.calls, 0);
    TEST_CHECK_EQ(topp->fail_stop, 1);
    context.gotError(false);
    context.gotFinish(false);

    // Mode 3: the bounded queue overflow warning runs the flush callback.
    context.assertOn(true);
    flushState.calls = 0;
    flushState.armed = true;
    tick(topp.get(), 3, 0xff, 0xff);
    flushState.armed = false;
    TEST_CHECK_NE(flushState.calls, 0);
    TEST_CHECK_EQ(topp->fail_bq, 1);

    // Mode 4: DPI-C import function disables assertions between two assertions.
    context.assertOn(true);
    tick(topp.get(), 4, 0xff, 0xff);
    TEST_CHECK_EQ(topp->fail_dpi, 1);

#ifdef T_OPT_ASSERT_CTL_HOIST_PRINTF
    constexpr bool customPrintf = true;
#else
    constexpr bool customPrintf = false;
#endif

    // Mode 5: $display runs the print hook, and the flush callback only with --autoflush.
    context.assertOn(true);
    flushState.calls = 0;
    flushState.armed = true;
#ifdef T_OPT_ASSERT_CTL_HOIST_PRINTF
    s_printfState.calls = 0;
    s_printfState.armed = true;
#endif
    tick(topp.get(), 5, 0xff, 0xff);
    flushState.armed = false;
#ifdef T_OPT_ASSERT_CTL_HOIST_PRINTF
    s_printfState.armed = false;
    TEST_CHECK_NE(s_printfState.calls, 0);
#endif
    if (expectAutoflush) {
        TEST_CHECK_NE(flushState.calls, 0);
    } else {
        TEST_CHECK_EQ(flushState.calls, 0);
    }
    TEST_CHECK_EQ(topp->fail_disp, (expectAutoflush || customPrintf) ? 1 : 11);

    // Mode 6: $display in a failure action turns failure actions off, so the second
    // assertion's failure action is skipped.
    resetAsserts(context);
    flushState.calls = 0;
    flushState.failOff = true;
    flushState.armed = true;
#ifdef T_OPT_ASSERT_CTL_HOIST_PRINTF
    s_printfState.calls = 0;
    s_printfState.failOff = true;
    s_printfState.armed = true;
#endif
    tick(topp.get(), 6, 0xff, 0xff);
    flushState.armed = false;
    flushState.failOff = false;
#ifdef T_OPT_ASSERT_CTL_HOIST_PRINTF
    s_printfState.armed = false;
    s_printfState.failOff = false;
    TEST_CHECK_NE(s_printfState.calls, 0);
#endif
    TEST_CHECK_EQ(topp->fail_cold_disp, (expectAutoflush || customPrintf) ? 1 : 11);
    resetAsserts(context);

    // Mode 7: overflowing a bounded queue by assignment runs the flush callback.
    context.assertOn(true);
    flushState.calls = 0;
    flushState.armed = true;
    tick(topp.get(), 7, 0xff, 0xff);
    flushState.armed = false;
    TEST_CHECK_NE(flushState.calls, 0);
    TEST_CHECK_EQ(topp->bq_assign_size, 2);
    TEST_CHECK_EQ(topp->fail_bq_assign, 1);

    // Mode 8: the flush callback of a $stop in a failure action turns off only failure actions.
    resetAsserts(context);
    flushState.calls = 0;
    flushState.failOff = true;
    flushState.armed = true;
    tick(topp.get(), 8, 0xff, 0xff);
    flushState.armed = false;
    flushState.failOff = false;
    TEST_CHECK_EQ(flushState.calls, 1);
    TEST_CHECK_EQ(context.assertOn(), true);
    TEST_CHECK_EQ(topp->fail_failoff, 1);

    // Mode 9: two failure actions $stop; only the second stop turns failure actions off.
    resetAsserts(context);
    flushState.calls = 0;
    flushState.failOff = true;
    flushState.mutateOnCall = 2;
    flushState.armed = true;
    tick(topp.get(), 9, 0xff, 0xff);
    flushState.armed = false;
    flushState.failOff = false;
    flushState.mutateOnCall = 1;
    TEST_CHECK_EQ(flushState.calls, 2);
    TEST_CHECK_EQ(topp->fail_multi, 11);
    resetAsserts(context);

    // Modes 10/11: $time/$realtime call sc_time_stamp(), which disables assertions.
    s_timeState.calls = 0;
    s_timeState.armed = true;
    tick(topp.get(), 10, 0xff, 0xff);
    s_timeState.armed = false;
    TEST_CHECK_NE(s_timeState.calls, 0);
    TEST_CHECK_EQ(topp->fail_time, 1);
    resetAsserts(context);
    s_timeState.calls = 0;
    s_timeState.armed = true;
    tick(topp.get(), 11, 0xff, 0xff);
    s_timeState.armed = false;
    TEST_CHECK_NE(s_timeState.calls, 0);
    TEST_CHECK_EQ(topp->fail_realtime, 1);
    resetAsserts(context);

    // Mode 12: $display on the normal path runs the print hook (and flush callback with
    // --autoflush).
    flushState.calls = 0;
    flushState.armed = true;
#ifdef T_OPT_ASSERT_CTL_HOIST_PRINTF
    s_printfState.calls = 0;
    s_printfState.armed = true;
#endif
    tick(topp.get(), 12, 0xff, 0xff);
    flushState.armed = false;
#ifdef T_OPT_ASSERT_CTL_HOIST_PRINTF
    s_printfState.armed = false;
    TEST_CHECK_NE(s_printfState.calls, 0);
#endif
    TEST_CHECK_EQ(topp->fail_hot_disp, (expectAutoflush || customPrintf) ? 1 : 11);
    resetAsserts(context);

    // Mode 13: $stop (not fatal) on the normal path runs the flush callback.
    flushState.calls = 0;
    flushState.armed = true;
    tick(topp.get(), 13, 0xff, 0xff);
    flushState.armed = false;
    TEST_CHECK_EQ(flushState.calls, 1);
    TEST_CHECK_EQ(topp->fail_hot_stop, 1);
    resetAsserts(context);

    // Mode 14: loop of 3 iterations (+100 each); the $stop in the first iteration turns
    // failure actions off for the remaining iterations.
    flushState.calls = 0;
    flushState.failOff = true;
    flushState.armed = true;
    tick(topp.get(), 14, 0xff, 0xff);
    flushState.armed = false;
    flushState.failOff = false;
    TEST_CHECK_EQ(flushState.calls, 1);
    TEST_CHECK_EQ(topp->fail_loop, 311);
    resetAsserts(context);

    // Mode 15: the $stop in an assumption's failure action turns failure actions off, so the
    // assertion after it skips its failure action.
    flushState.calls = 0;
    flushState.failOff = true;
    flushState.armed = true;
    tick(topp.get(), 15, 0xff, 0xff);
    flushState.armed = false;
    flushState.failOff = false;
    TEST_CHECK_EQ(flushState.calls, 1);
    TEST_CHECK_EQ(topp->fail_prune, 111);
    resetAsserts(context);

    // Mode 15 again, the $stop turning assertions off instead: the assertion after it is
    // skipped entirely (fail_prune accumulates, 111 + 111).
    flushState.calls = 0;
    flushState.armed = true;
    tick(topp.get(), 15, 0xff, 0xff);
    flushState.armed = false;
    TEST_CHECK_EQ(flushState.calls, 1);
    TEST_CHECK_EQ(context.assertOn(), false);
    TEST_CHECK_EQ(topp->fail_prune, 222);
    resetAsserts(context);

    // Mode 16: the $stop in one operand of an assignment turns assertions off; an operand
    // evaluated before it runs its failure action (1), one evaluated after it (bit 1 set)
    // skips it (2).
    flushState.calls = 0;
    flushState.armed = true;
    tick(topp.get(), 16, 0xff, 0xff);
    flushState.armed = false;
    TEST_CHECK_EQ(flushState.calls, 1);
    TEST_CHECK_EQ(static_cast<int>(topp->exprstmt_a), (topp->exprstmt_a & 2) ? 2 : 1);
    TEST_CHECK_EQ(static_cast<int>(topp->exprstmt_b), (topp->exprstmt_b & 2) ? 2 : 1);
    resetAsserts(context);

    // Mode 17: the $stop turns assertions off before the $display arguments right after it
    // are evaluated, so their failure actions are skipped. With --autoflush the $display
    // also runs the flush callback.
    flushState.calls = 0;
    flushState.armed = true;
    tick(topp.get(), 17, 0xff, 0xff);
    flushState.armed = false;
    TEST_CHECK_EQ(flushState.calls, expectAutoflush ? 2 : 1);
    TEST_CHECK_EQ(topp->fail_merge, 0);
    resetAsserts(context);

    // Mode 18: as mode 17, but $time in the $display arguments turns assertions on again
    // before the assertions there, so both failure actions run.
    flushState.calls = 0;
    flushState.armed = true;
    s_timeState.calls = 0;
    s_timeState.assertOn = true;
    s_timeState.armed = true;
    tick(topp.get(), 18, 0xff, 0xff);
    s_timeState.armed = false;
    s_timeState.assertOn = false;
    flushState.armed = false;
    TEST_CHECK_EQ(flushState.calls, expectAutoflush ? 2 : 1);
    TEST_CHECK_NE(s_timeState.calls, 0);
    TEST_CHECK_EQ(topp->fail_merge_time, 2);
    resetAsserts(context);

    // Mode 19: building a queue of bounded queues overflows the element bound, which runs
    // the flush callback.
    flushState.calls = 0;
    flushState.armed = true;
    tick(topp.get(), 19, 0xff, 0xff);
    flushState.armed = false;
    TEST_CHECK_NE(flushState.calls, 0);
    TEST_CHECK_EQ(topp->bq_nested_size, 1);
    TEST_CHECK_EQ(topp->fail_bq_nested, 1);
    resetAsserts(context);

    Verilated::removeFlushCb(flushDisableAsserts, &flushState);
    topp->final();

    if (errors) return 1;
    std::printf("*-* All Finished *-*\n");
    return 0;
}
