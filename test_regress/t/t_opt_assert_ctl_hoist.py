#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Andy Tomlin
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('vlt')

test.compile(verilator_flags2=["--assert", "--stats", "--debug-check", "-fno-inline"])

test.execute()

# sub_hoist has 3 assertions each querying ASSERT_CTL_ON and ASSERT_CTL_FAIL_ON
# -> 2 redundant calls of each eliminated = 4 total.
test.file_grep(test.stats, r'Optimizations, FuncOpt assertCtlGet eliminated\s+(\d+)', 4)

# Verify sub_hoist contains only 1 ASSERT_CTL_ON and 1 ASSERT_CTL_FAIL_ON call.
hoist_cpp = test.obj_dir + "/" + test.vm_prefix + "_sub_hoist__0.cpp"
with open(hoist_cpp, 'r', encoding='utf-8') as f:
    src = f.read()

if src.count("ASSERT_CTL_ON") != 1:
    test.error(f"Expected 1 ASSERT_CTL_ON in sub_hoist, found {src.count('ASSERT_CTL_ON')}")
if src.count("ASSERT_CTL_FAIL_ON") != 1:
    test.error(f"Expected 1 ASSERT_CTL_FAIL_ON in sub_hoist, found {src.count('ASSERT_CTL_FAIL_ON')}")

# Verify sub_no_hoist_ctl and sub_no_hoist_call did NOT hoist.
for sub in ("sub_no_hoist_ctl", "sub_no_hoist_call"):
    sub_cpp = test.obj_dir + "/" + test.vm_prefix + "_" + sub + "__0.cpp"
    with open(sub_cpp, 'r', encoding='utf-8') as f:
        sub_src = f.read()
    if "__VassertOn_" in sub_src:
        test.error(f"Should not hoist assertCtlGet in {sub}")

test.passes()
