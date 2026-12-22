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
test.golden_filename = "t/" + test.name + ".$VERILATOR_FORMAT.out"

test.compile(
    verilator_flags2=["--binary", "--trace-fst", "--trace-saif", "--trace-vcd", "--stats"])

test.file_grep(test.stats, r'Optimizations, DFG, RtmdSeparate, variables copied\s+(\d+)', 7)
test.file_grep(test.stats, r'Optimizations, DFG, RtmdSeparate, variables reused\s+(\d+)', 1)
test.file_grep(test.stats, r'Optimizations, DFG, BreakCycles, prev vertices inserted\s+(\d+)', 2)

test.execute()

test.trace_identical(test.trace_filename, test.golden_filename)

test.passes()
