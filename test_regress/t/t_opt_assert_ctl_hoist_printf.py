#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('vlt')

test.top_filename = "t/t_opt_assert_ctl_hoist_cb.v"

# A user print hook, compiled into all C++ including the runtime, turns assertions off
# from within $display.
test.compile(
    make_top_shell=False,
    make_main=False,
    verilator_flags2=[
        "--exe", "--assert", "--stats", "--debug-check", "-fno-inline", "-CFLAGS",
        "'-include " + test.t_dir + "/t_opt_assert_ctl_hoist_printf.h'",
        test.t_dir + "/t_opt_assert_ctl_hoist_cb.cpp"
    ],
)

test.execute()

# Same counts as t_opt_assert_ctl_hoist_cb
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl queries eliminated\s+(\d+)', 18)
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl query reloads\s+(\d+)', 16)

test.passes()
