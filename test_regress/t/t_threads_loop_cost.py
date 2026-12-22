#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('vltmt')

test.compile(verilator_flags2=["--stats", "--unroll-count", "64"], threads=2)

test.execute()

test.file_grep(test.stats,
               r'Optimizations, Loop unrolling, Failed - reached --unroll-count\s+(\d+)', 1)

# The loop dominates the critical path, so many iterations of it cost over 3000
cost = int(test.file_grep(test.stats, r'MTask graph, final, critical path cost\s+(\d+)')[0])
if cost < 3000:
    test.error("Cost of loop that is not unrolled is too low: " + str(cost))

test.passes()
