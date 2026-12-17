// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain, for
// any use, without warranty, 2026 by Antmicro.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

#include "verilated.h"

#include "TestCheck.h"

int errors = 0;

static_assert(VlIsVlWide<VlWide<3>>::value, "VlWide uses contiguous word storage");
static_assert(!VlIsVlWide<Vl4Wide<3>>::value, "Vl4Wide uses interleaved four-state storage");

int main(int argc, char** argv) {
    VerilatedContext context;
    context.commandArgs(argc, argv);

    {
        alignas(EData) unsigned char buffer[9];
        for (auto& byte : buffer) byte = 0xa5U;
        const IData fd = VL_FOPEN_NN("t/t_sys_file_basic_input.dat", "r");
        TEST_CHECK_NZ(fd);
        const IData got = VL_FGETS_IXI(37, static_cast<void*>(buffer + 1), fd);
        VL_FCLOSE_I(fd);
        TEST_CHECK_HEX_EQ(got, 3U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[0]), 0xa5U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[1]), 0x0aU);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[2]), 0x69U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[3]), 0x68U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[4]), 0U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[5]), 0U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[6]), 0xa5U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[7]), 0xa5U);
        TEST_CHECK_HEX_EQ(static_cast<unsigned>(buffer[8]), 0xa5U);
    }

    {
        Vl4Wide<3> wide{};
        wide.aval_mut()[0] = 0x12345678U;
        wide.aval_mut()[1] = 0x9abcdef0U;
        wide.aval_mut()[2] = 0x13579bdfU;
        for (size_t i = 0; i < 3; ++i) wide.bval_mut()[i] = 0xffffffffU;
        const IData fd = VL_FOPEN_NN(VL_STRINGIFY(TEST_OBJ_DIR) "/wide.txt", "r");
        TEST_CHECK_NZ(fd);
        const IData got = VL_FGETS_IXI(72, wide.aval_mut(), fd);
        VL_FCLOSE_I(fd);
        TEST_CHECK_EQ(got, 5U);
        TEST_CHECK_HEX_EQ(wide.aval()[0], 0x6964650aU);
        TEST_CHECK_HEX_EQ(wide.aval()[1], 0x77U);
        TEST_CHECK_HEX_EQ(wide.aval()[2], 0U);
        TEST_CHECK_HEX_EQ(wide.bval()[0], 0xffffffffU);
        TEST_CHECK_HEX_EQ(wide.bval()[1], 0xffffffffU);
        TEST_CHECK_HEX_EQ(wide.bval()[2], 0xffffffffU);
        TEST_CHECK_EQ(VL_TO_STRING_W(3, wide.aval()), "'h776964650a");

        const IData eofFd = VL_FOPEN_NN(VL_STRINGIFY(TEST_OBJ_DIR) "/wide.txt", "r");
        TEST_CHECK_NZ(eofFd);
        VL_FGETS_IXI(72, wide.aval_mut(), eofFd);
        const Vl4Wide<3> beforeEof = wide;
        const IData eofGot = VL_FGETS_IXI(72, wide.aval_mut(), eofFd);
        TEST_CHECK_EQ(eofGot, 0U);
        VL_FCLOSE_I(eofFd);
        for (size_t i = 0; i < 3; ++i) {
            TEST_CHECK_HEX_EQ(wide.aval()[i], beforeEof.aval()[i]);
            TEST_CHECK_HEX_EQ(wide.bval()[i], beforeEof.bval()[i]);
        }
    }

    {
        Vl4Wide<3> lhs{};
        Vl4Wide<3> rhs{};
        Vl4Wide<3> quotient{};
        quotient.aval_mut()[0] = 0x01234567U;
        quotient.aval_mut()[1] = 0x89abcdefU;
        quotient.aval_mut()[2] = 0xfedcba98U;
        quotient.bval_mut()[0] = 0x13579bdfU;
        quotient.bval_mut()[1] = 0x2468ace0U;
        quotient.bval_mut()[2] = 0xaaaaaaaaU;
        lhs.aval_mut()[0] = 100U;
        rhs.aval_mut()[0] = 3U;
        VL_DIV_WWW(72, quotient.aval_mut(), lhs.aval(), rhs.aval());
        TEST_CHECK_HEX_EQ(quotient.aval()[0], 33U);
        TEST_CHECK_HEX_EQ(quotient.aval()[1], 0U);
        TEST_CHECK_HEX_EQ(quotient.aval()[2], 0U);
        TEST_CHECK_EQ(VL_ITOR_D_W(72, quotient.aval()), 33.0);
        TEST_CHECK_HEX_EQ(quotient.bval()[0], 0x13579bdfU);
        TEST_CHECK_HEX_EQ(quotient.bval()[1], 0x2468ace0U);
        TEST_CHECK_HEX_EQ(quotient.bval()[2], 0xaaaaaaaaU);

        Vl4Wide<3> unsignedValue{};
        unsignedValue.aval_mut()[0] = 3U;
        unsignedValue.aval_mut()[1] = 1U;
        unsignedValue.bval_mut()[0] = 0x01234567U;
        unsignedValue.bval_mut()[1] = 0x89abcdefU;
        unsignedValue.bval_mut()[2] = 0xfedcba98U;
        TEST_CHECK_EQ(VL_ITOR_D_W(72, unsignedValue.aval()), 4294967299.0);
        TEST_CHECK_HEX_EQ(unsignedValue.bval()[0], 0x01234567U);
        TEST_CHECK_HEX_EQ(unsignedValue.bval()[1], 0x89abcdefU);
        TEST_CHECK_HEX_EQ(unsignedValue.bval()[2], 0xfedcba98U);

        Vl4Wide<3> signedValue{};
        signedValue.aval_mut()[0] = 0U;
        signedValue.aval_mut()[1] = 0xffffffffU;
        signedValue.aval_mut()[2] = 0xffU;
        signedValue.bval_mut()[0] = 0x13579bdfU;
        signedValue.bval_mut()[1] = 0x2468ace0U;
        signedValue.bval_mut()[2] = 0xaaaaaaaaU;
        TEST_CHECK_EQ(VL_ISTOR_D_W(72, signedValue.aval()), -4294967296.0);
        TEST_CHECK_HEX_EQ(signedValue.bval()[0], 0x13579bdfU);
        TEST_CHECK_HEX_EQ(signedValue.bval()[1], 0x2468ace0U);
        TEST_CHECK_HEX_EQ(signedValue.bval()[2], 0xaaaaaaaaU);
    }

    {
        const C4Data scalar{0U, 0xfU};
        TEST_CHECK_EQ(VL_TO_STRING(scalar), "'hz");

        Vl4Wide<3> wide{};
        wide.aval_mut()[0] = 1U;
        wide.bval_mut()[0] = 0xf0U;
        wide.aval_mut()[1] = 0xfU;
        wide.bval_mut()[1] = 0xfU;
        TEST_CHECK_EQ(VL_TO_STRING(wide), "'hx000000z1");

        VlQueue<Vl4Wide<3>> queue;
        queue.push_back(wide);
        TEST_CHECK_EQ(VL_TO_STRING(queue), "'{'hx000000z1}");
    }

    {
        Vl4Wide<3> wide{};
        wide.aval_mut()[0] = 0U;
        wide.aval_mut()[1] = 0U;
        wide.aval_mut()[2] = 1U;
        wide.bval_mut()[0] = 0x12345678U;
        wide.bval_mut()[1] = 0x9abcdef0U;
        wide.bval_mut()[2] = 0x13579bdfU;
        TEST_CHECK_EQ(VL_CLOG2_W(3, vl_wide_input(wide)), 64U);
        TEST_CHECK_EQ(VL_CLOG2_W(3, vl_wide_input(wide.aval())), 64U);
        TEST_CHECK_EQ(VL_CLOG2_W(3, vl_wide_input(wide.aval_mut())), 64U);
        TEST_CHECK_HEX_EQ(wide.bval()[0], 0x12345678U);
        TEST_CHECK_HEX_EQ(wide.bval()[1], 0x9abcdef0U);
        TEST_CHECK_HEX_EQ(wide.bval()[2], 0x13579bdfU);
    }

    {
        const char* argsp[] = {"+ONE=5"};
        context.commandArgsAdd(1, argsp);
        EData words[2] = {0U, 0xdecafbadU};
        const IData got = VL_VALUEPLUSARGS_INW(8, "ONE=%d", WXDataOutP<>::external(words));
        TEST_CHECK_EQ(got, 1U);
        TEST_CHECK_EQ(words[0], 5U);
        TEST_CHECK_HEX_EQ(words[1], 0xdecafbadU);
    }

    if (errors != 0) return 10;
    VL_PRINTF("*-* All Finished *-*\n");
    return 0;
}
