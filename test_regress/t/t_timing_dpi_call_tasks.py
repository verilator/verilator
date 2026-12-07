#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import re

import vltest_bootstrap

test.scenarios("simulator")
test.enable_tsan()

verilator_flags = ["--binary"]
if re.search(r"g\+\+|GCC", test.cxx_version):
    verilator_flags.extend(["-CFLAGS", "-Werror=subobject-linkage"])

test.compile(
    v_flags2=[test.pli_filename, "t/t_timing_dpi_call_tasks_2.cpp"],
    verilator_flags2=verilator_flags,
)

test.execute()

test.passes()
