#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Andy Tomlin
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('vlt')

test.compile(verilator_flags2=["--stats", "--debug-check"])

test.execute()

test.file_grep(test.stats, r'Optimizations, Prelim string locals sunk\s+(\d+)', 3)

# Verify the loop's std::string temporary was sunk into the enclosing if-branch
# (outside the while loop), not inside the loop body.
root_cpp = test.obj_dir + "/" + test.vm_prefix + "___024root__0.cpp"
with open(root_cpp, 'r', encoding='utf-8') as f:
    src = f.read()

while_pos = src.find("while (")
if while_pos < 0:
    test.error("Expected while loop in generated C++")
loop_block = src[while_pos:src.find("if (VL_UNLIKELY(((2U", while_pos)]
if "std::string" in loop_block:
    test.error("std::string temporary should not be sunk inside while loop")

test.passes()
