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
test.top_filename = 't/t_inst_port_complex_top_unsup.v'

test.compile(
    verilator_flags2=['--json-only', '--json-only-output', test.obj_dir + '/out.json'],
    verilator_make_gmake=False,
    make_top_shell=False,
    make_main=False,
    fails=True,
    expect_filename=test.golden_filename)

test.passes()
