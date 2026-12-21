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

test.compile(
    make_top_shell=False,
    make_main=False,
    verilator_flags2=[
        "--exe", "--assert", "--stats", "--debug-check", "-fno-inline",
        test.pli_filename
    ],
)

test.execute()

# Eliminated: repeated assertion-control queries shared per block. Reloads: shared
# queries read again after a $display/$stop in a failure action or other error path.
# sub_cb_stop: assertion-enable and failure-enable shared (2), each read again after
#   the default failure action (2).
# sub_cb_display: its block is an error path, as it holds a $display; both shared (2),
#   each read again after its 3 displays (6).
# sub_cb_cold_disp, sub_cb_stop_failoff: failure-enable shared (1 each), read again
#   after the failure action (1 each).
# sub_cb_stop_multi: failure-enable used 3 times (2), read again after 2 stops (2).
# sub_cb_loop: both shared (2), each read again after the stop (2).
# Every other module: 0.
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl queries eliminated\s+(\d+)', 10)
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl query reloads\s+(\d+)', 14)

test.passes()
