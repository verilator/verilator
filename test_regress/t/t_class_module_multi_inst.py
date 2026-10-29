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

test.compile(verilator_flags2=["--binary", "--stats"])

test.execute()

# For each instance but the first: 'all' and 16 modules it instantiates, 2 more of
# 'static_var', and one each of 'ref_var' with P=7 and with P=8, 'agent', and 'derived'
test.file_grep(test.stats, r'Param, Module copies for classes\s+(\d+)', 23)

test.passes()
