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

test.top_filename = "t/t_vpi_force_unpacked.v"
test.pli_filename = "t/t_vpi_force_unpacked.cpp"

test.compile(make_pli=True,
             verilator_flags2=[
                 "--binary --vpi --public-flat-rw +define+TEST_ASSIGN", test.pli_filename
             ])

test.execute(use_libvpi=True)

test.passes()
