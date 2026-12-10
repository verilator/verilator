#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2024 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('simulator')
test.top_filename = "t/t_clk_latch.v"
test.pli_filename = 't/t_clk_first.cpp'

test.compile(v_flags2=["--exe", '+define+EDGE_DETECT_STYLE', test.pli_filename], make_main=False)

test.execute()

test.passes()
