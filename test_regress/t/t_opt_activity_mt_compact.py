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

test.compile(verilator_flags2=['--binary', '--opt-activity', '--opt-activity-hoist',
                               '--stats'],
             threads=2)

test.execute(expect_filename=test.golden_filename)

test.file_grep(test.stats, r'ActivityHoist, Blocks\s+(\d+)', 5)
test.file_grep(test.stats, r'ActivityHoist, Computation statements\s+(\d+)', 1)
test.file_grep(test.stats, r'ActivityHoist, Register commits\s+(\d+)', 6)
test.file_grep(test.stats, r'Activity, Compact NBA supernodes\s+(\d+)', 5)

test.passes()
