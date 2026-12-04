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

test.compile(verilator_flags2=['--binary', '--opt-activity', '-fno-decompose-unpacked',
                              '--stats'])

test.execute()

if not test.vltmt:
    test.file_grep(test.obj_dir + '/' + test.vm_prefix + '___024root__0__Slow.cpp',
                   r'__VactInit_\d+ = 0;')
if not test.vltmt:
    test.file_grep(test.stats, r'Activity, Instrumented functions\s+(\d+)', 1)
    test.file_grep(test.stats, r'Activity, Supernodes\s+(\d+)', 4)

test.passes()
