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

test.top_filename = 't/t_covergroup_auto_exclusions.v'

test.compile(verilator_flags2=[
    '--binary', '--coverage-user', '--protect-ids', '--protect-key AUTO_EXCLUSION_KEY',
    '-Wno-INSECURE'
],
             threads=(2 if test.vltmt else 1))

test.execute(all_run_flags=[" +verilator+coverage+file+" + test.coverage_filename])

test.file_grep_not(
    test.coverage_filename,
    r'cg_partition|cg_explicit|cg_projection|cg_wide_cross|t_covergroup_auto_exclusions|enabled_bin'
)

test.passes()
