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

test.compile(make_pli=True,
             verilator_flags2=["--vpi --public-flat-rw --trace-vcd", test.pli_filename])

test.execute(use_libvpi=True)

if test.vlt_all:
    test.vcd_identical(test.trace_vcd_filename, test.golden_filename)

test.passes()
