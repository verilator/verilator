#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('vlt_all')
test.top_filename = "t/t_opt_combine_indirect.v"

test.compile(verilator_flags2=["--stats", "--protect-ids", "--protect-key", "SECRET_KEY"])

test.execute()

test.file_grep(test.stats, r'Optimizations, Combine, CFuncs combined with indirection\s+(\d+)',
               6 if test.vltmt else 1)
test.file_grep(test.stats, r'Optimizations, Combine, CFuncs combined without indirection\s+(\d+)',
               0 if test.vltmt else 3)
test.file_grep(test.stats, r'Optimizations, Combine, indirect vars created\s+(\d+)',
               12 if test.vltmt else 8)

test.passes()
