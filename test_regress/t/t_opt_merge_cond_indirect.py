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

test.compile(verilator_flags2=["--binary", "--stats", test.pli_filename])

# The instances of 'sub' must combine through indirect variables
test.file_grep(test.stats, r'Optimizations, Combine, indirect vars created\s+(\d+)', 2)
# The 'if (en)' statements are on both sides of the DPI call, and must not merge
test.file_grep(test.stats, r'Optimizations, MergeCond merges\s+(\d+)', 0)

test.execute()

test.passes()
