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

# Eliminated: sub_hoist 7, sub_hoist_nested 2, sub_hoist_kill 15, sub_hoist_fold 16,
# sub_construct #(.KIND(0)) 2
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl queries eliminated\s+(\d+)', 42)
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl query reloads\s+(\d+)', 0)

test.passes()
