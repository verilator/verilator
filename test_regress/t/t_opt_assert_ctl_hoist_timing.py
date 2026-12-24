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

if not test.have_coroutines:
    test.skip("No coroutine support")

test.compile(verilator_flags2=["--assert", "--timing", "--stats", "--debug-check", "-fno-inline"])

test.execute()

# A disable fork between the task's assertions may resume other processes, so the
# assertions share no assertion-control query.
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl queries eliminated\s+(\d+)', 0)
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtl query reloads\s+(\d+)', 0)

test.passes()
