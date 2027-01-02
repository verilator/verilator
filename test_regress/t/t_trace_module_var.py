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

test.compile(verilator_flags2=["--trace-vcd", "--trace-underscore", test.vlt_filename])

test.execute()

test.file_grep_count(test.trace_filename, r" _wide \[", 1)
test.file_grep_count(test.trace_filename, r" _keep ", 3)
test.file_grep_not(test.obj_dir + "/" + test.vm_prefix + "___024root.h", r"selected.*_wide;")

test.passes()
