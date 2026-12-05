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

test.file_grep(test.stats, r'Activity, MTask active predicates\s+(\d+)', 2)
test.file_grep(test.stats, r'Activity, Seed supernodes\s+(\d+)', 0)

if test.vltmt:
    test.file_grep(test.obj_dir + '/' + test.vm_prefix + '__ExecGraph__Slow.cpp',
                   r'__active')
    test.file_grep(test.obj_dir + '/' + test.vm_prefix + '__ExecGraph__Slow.cpp',
                   r'VL_THREADS_SERIAL_COST, true, true')

test.passes()
