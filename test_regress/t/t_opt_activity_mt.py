#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import os
import vltest_bootstrap

test.scenarios('vltmt')

off_log = test.obj_dir + "/mt_off.log"
test.compile(verilator_flags2=['--binary', '--stats'], threads=2)
test.execute(logfile=off_log)
test.file_grep_not(test.stats, r'ActivityHoist, Blocks')

test.obj_dir += "_on"
os.makedirs(test.obj_dir, exist_ok=True)
for index, flag in enumerate(test.verilator_flags):
    if flag == "-Mdir":
        test.verilator_flags[index + 1] = test.obj_dir
test.stats = test.obj_dir + "/V" + test.name + "__stats.txt"

on_log = test.obj_dir + "/mt_on.log"
test.compile(verilator_flags2=['--binary', '--opt-activity', '--opt-activity-hoist',
                              '--stats'],
             threads=2)
test.execute(logfile=on_log)

test.file_grep(test.stats, r'ActivityHoist, Blocks\s+([1-9]\d*)')
test.file_grep(test.stats, r'ActivityHoist, Register commits\s+([1-9]\d*)')
test.file_grep(test.stats, r'Activity, NBA supernodes\s+([1-9]\d*)')


def result_lines(filename):
    with open(filename, encoding='utf8') as file:
        return [line for line in file if not line.startswith('- ')]


on_clean = test.obj_dir + "/mt_on.clean.log"
off_clean = test.obj_dir + "/mt_off.clean.log"
with open(on_clean, 'w', encoding='utf8') as file:
    file.writelines(result_lines(on_log))
with open(off_clean, 'w', encoding='utf8') as file:
    file.writelines(result_lines(off_log))
test.files_identical(on_clean, off_clean)

test.passes()
