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
test.top_filename = "t/t_module_default_clone.v"

test.compile(verilator_flags2=["--binary", "--stats", "-GN=11", "+define+EXPECT_N=11"])

# The top, plus one clone of leaf for each distinct parameter set
test.file_grep(test.stats, r'Param, Specializations cloned\s+(\d+)', 4)

test.execute()

test.passes()
