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

test.compile(
    make_top_shell=False,
    make_main=False,
    verilator_flags2=['--cc', '--exe', '--public-flat-rw', '--trace-vcd', test.pli_filename])

test.execute()

# Runtime trace must expose external port names without __Vport* proxies
vcd = test.obj_dir + '/simx.vcd'
test.file_grep(vcd, r'\$var wire 4 \S+ a ')
test.file_grep(vcd, r'\$var wire 4 \S+ y ')
test.file_grep(vcd, r'\$var wire 4 \S+ p ')
test.file_grep_not(vcd, r'__Vport')

test.passes()
