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

test.compile(verilator_flags2=['--binary', '--opt-activity', '--stats'])

test.execute()

test.file_grep_not(test.stats, r'Activity,')
test.file_grep_not(test.obj_dir + '/' + test.vm_prefix + '___024root__0.cpp',
                   r'__VactBits|__VactInit_')

test.passes()
