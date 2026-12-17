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

    if (errors != 0) return 10;
    VL_PRINTF("*-* All Finished *-*\n");
    return 0;
}
