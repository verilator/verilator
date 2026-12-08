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
test.top_filename = "t/t_program_reactive.v"

# Debug output lists threads awaiting the Reactive region; -fno-gate keeps the empty initial
test.compile(verilator_flags2=["--binary", "-fno-gate", "-CFLAGS", "-DVL_DEBUG"])

test.execute(all_run_flags=["+verilator+debug"])

test.file_grep(test.run_log_filename, r'Awaiting Reactive region resumption')

test.passes()
