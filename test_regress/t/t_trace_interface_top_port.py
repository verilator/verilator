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
test.top_filename = "t/t_interface_top_port.v"
test.pli_filename = "t/t_interface_top_port.cpp"

test.compile(make_main=False,
             verilator_flags2=["--timing --cc --exe --trace-vcd", test.pli_filename])

test.execute()

test.trace_identical(test.trace_filename, test.golden_filename)

test.passes()
