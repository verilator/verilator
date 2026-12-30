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

test.compile(verilator_flags2=["--stats", "--unroll-count", "1000"], verilator_make_gmake=False)

# 1 is as good as a uniformly random hash, near 0 clustered
ratio = test.file_grep(test.stats,
                       r'Optimizations, DFG, Peephole, hash table uniformity ratio\s+([\d.]+)')
if float(ratio[0]) < 0.5:
    test.error("Hash table uniformity " + ratio[0] + " is below 0.5")

test.passes()
