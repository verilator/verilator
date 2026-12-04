#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import os
import shutil
import vltest_bootstrap

test.scenarios('simulator')
test.top_filename = "t/t_opt_activity_basic.v"

test.compile(verilator_flags2=['--binary', '--trace', '-DACTIVITY_DUMP', '--stats'])
test.execute()
test.file_grep_not(test.stats, r'Activity, Supernodes')
off_vcd = test.obj_dir + "/activity_off.vcd"
shutil.copyfile(test.trace_filename, off_vcd)

test.v_flags = [flag for flag in test.v_flags
                if 'TEST_DUMPFILE' not in flag and 'TEST_OBJ_DIR' not in flag]
test.obj_dir += "_on"
os.makedirs(test.obj_dir, exist_ok=True)
for index, flag in enumerate(test.verilator_flags):
    if flag == "-Mdir":
        test.verilator_flags[index + 1] = test.obj_dir
test.stats = test.obj_dir + "/V" + test.name + "__stats.txt"

test.compile(verilator_flags2=['--binary', '--opt-activity', '--trace',
                                  '-DACTIVITY_DUMP', '--stats'])
test.execute()
if not test.vltmt:
    test.file_grep(test.stats, r'Activity, Instrumented functions\s+(\d+)', 1)
if shutil.which('wavediff'):
    test.vcd_identical(test.trace_filename, off_vcd)
else:
    test.files_identical(test.trace_filename, off_vcd)

test.passes()
