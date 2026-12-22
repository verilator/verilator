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

test.compile(
    make_top_shell=False,
    make_main=False,
    verilator_flags2=[
        "--exe", "--assert", "--autoflush", "--stats", "--debug-check", "-fno-inline", "-CFLAGS",
        "-DTEST_EXPECT_AUTOFLUSH", test.t_dir + "/t_opt_assert_ctl_hoist_cb.cpp"
    ],
)

test.execute()

# With --autoflush every $display may run a flush callback, so only blocks without a
# $display share queries:
# sub_cb_stop_failoff: failure-enable shared (1), read again after the stop (1).
# sub_cb_stop_multi: failure-enable used 3 times (2), read again after 2 stops (2).
# sub_cb_loop: both shared (2), each read again after the stop (2).
# sub_cb_prune: four queries shared (4), the two assertion queries read again after the
#   stop (2).
# sub_cb_exprstmt: both probe queries shared (2), read again after the stop (2).
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl queries eliminated\s+(\d+)', 11)
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl query reloads\s+(\d+)', 9)

test.passes()
