#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import re

import vltest_bootstrap

test.scenarios('simulator')

test.compile(verilator_flags2=["--binary", "--stats"])

test.execute()

if test.vlt_all:
    # Each block expected to be made combinational is marked in the source
    nConverted = len(re.findall(r'// Converted\b', test.file_contents(test.top_filename)))
    test.file_grep(test.stats, r'Optimizations, Active, always made combinational\s+(\d+)',
                   nConverted)

test.passes()
