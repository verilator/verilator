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
# sub_cb_display: both shared (2), each read again after its $display (2).
# sub_cb_cold_disp, sub_cb_stop_failoff: failure-enable shared (1 each), read again
#   after the failure action (1 each).
# sub_cb_stop_multi: failure-enable used 3 times (2), read again after 2 stops (2).
# sub_cb_loop: both shared (2), each read again after the stop (2).
# sub_cb_prune: assumption-enable, assumption failure-enable, assertion-enable and
#   assertion failure-enable each shared (4); only the two assertion queries are read after
#   the stop (2), the assumption queries are not read again.
# sub_cb_exprstmt: both probe queries shared (2); the stop is inside an expression whose
#   other operands may be evaluated after it, so both are read again after it (2).
# sub_cb_merge: both probe queries shared (2), read again after the stop (2), as the
#   $display after it evaluates them in its arguments.
# Every other module: 0.
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl queries eliminated\s+(\d+)', 18)
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl query reloads\s+(\d+)', 16)

test.passes()
