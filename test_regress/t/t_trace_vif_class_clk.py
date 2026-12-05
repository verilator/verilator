#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('simulator')

test.compile(verilator_flags2=['--binary --trace-vcd'])

test.execute()

# Expect 5 posedges and 5 low samples in VCD for the class-driven interface clock, plus
# 2 highs and 3 lows (including the initial value) for the sub-interface member toggled on the
# 4 negedges.
test.file_grep_count(test.trace_vcd_filename, r'(?m)^1[!-~]$', 7)
test.file_grep_count(test.trace_vcd_filename, r'(?m)^0[!-~]$', 8)

test.passes()
