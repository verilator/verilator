// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2008 Lane Brooks
// SPDX-License-Identifier: CC0-1.0

#include VM_PREFIX_INCLUDE

VM_PREFIX* tb = nullptr;

double sc_time_stamp() { return 0; }

bool check() {
    bool pass;
    int Z;
    if (tb->SEL) {
        Z = tb->A;
    } else {
        Z = tb->B;
    }

    if (tb->Z == tb->Y1 && tb->Z == tb->Y2 && tb->Z == Z) {
        printf("PASS: ");
        pass = true;
    } else {
        printf("FAIL: ");
        pass = false;
    }
#ifdef TEST_VERBOSE
    printf("SEL=%d A=%d B=%d Z=%d Y1=%d Y2=%d\n", tb->SEL, tb->A, tb->B, tb->Z, tb->Y1, tb->Y2);
#endif
    return pass;
}

static bool checkArrayInout() {
#ifdef T_TRI_INOUT_PINS_INOUT
    const bool sel = tb->SEL;
    return tb->array_pad__en[0] == (sel ? 0x7f : 0) && tb->array_pad__en[1] == (sel ? 0 : 0x7f)
           && tb->array_pad__out[0] == (sel && tb->A ? 0x7f : 0)
           && tb->array_pad__out[1] == (!sel && tb->B ? 0x7f : 0)
           && tb->array_read[0] == tb->array_pad[0] && tb->array_read[1] == tb->array_pad[1];
#else
    return tb->array_read[0] == (tb->SEL && tb->A ? 0x7f : 0)
           && tb->array_read[1] == (!tb->SEL && tb->B ? 0x7f : 0);
#endif
}

int main() {
    bool pass = true;

    Verilated::debug(0);
    tb = new VM_PREFIX{"tb"};

    // loop through every possibility and check the result
    for (tb->SEL = 0; tb->SEL < 2; tb->SEL++) {
        for (tb->A = 0; tb->A < 2; tb->A++) {
            for (tb->B = 0; tb->B < 2; tb->B++) {
#ifdef T_TRI_INOUT_PINS_INOUT
                tb->array_pad[0] = tb->SEL ? (tb->A ? 0x7f : 0) : 0x55;
                tb->array_pad[1] = tb->SEL ? 0x2a : (tb->B ? 0x7f : 0);
#endif
                tb->eval();
                if (!check() || !checkArrayInout()) pass = false;
            }
        }
    }
    tb->SEL = tb->A = tb->B = 0;

    for (int i = 0; i < 256; ++i) {
        tb->clk = 0;
        tb->eval();
        tb->clk = 1;
        tb->eval();
        if (tb->done) break;
        if (i + 1 == 256) pass = false;
    }

    if (pass) {
        VL_PRINTF("*-* All Finished *-*\n");
        tb->final();
    } else {
        vl_fatal(__FILE__, __LINE__, "top", "Unexpected results from inout test\n");
    }
    VL_DO_DANGLING(delete tb, tb);
    return 0;
}
