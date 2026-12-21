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

# --coverage-user enables $coverage_control
test.compile(
    verilator_flags2=["--assert", "--stats", "--debug-check", "-fno-inline", "--coverage-user"])

test.execute()

# Repeated assertion-control queries shared per block:
# sub_hoist 7 (5 assertion-enable, 2 pass-action), sub_hoist_nested 2,
# sub_hoist_kill 15 (assertion-enable, failure-enable and kill, across both properties),
# sub_hoist_fold 16 (the folded check is shared separately from the others),
# sub_construct KIND 0 2; every other module 0.
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl queries eliminated\s+(\d+)', 42)
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl query reloads\s+(\d+)', 0)

test.passes()
