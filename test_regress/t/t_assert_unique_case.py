#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2024 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('simulator')
test.top_filename = "t/t_assert_unique_case_bad.v"

test.compile(
    verilator_flags2=["-x-assign 0 --assert-case --no-stop-fail --stats +define+NO_STOP_FAIL"])

test.execute()

test.file_grep(test.stats, r'Optimizations, Cases proven assertions\s+(\d+)', 2)

# --vltmt may reorder the assertion firings
test.files_identical_sorted(test.obj_dir + "/vlt_sim.log", test.golden_filename, "logfile")

test.passes()
