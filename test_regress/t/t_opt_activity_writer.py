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

test.compile(verilator_flags2=['--binary', '--stats'])
test.execute()
off_log = test.obj_dir + "/sim_off.log"
shutil.copyfile(test.obj_dir + "/vlt_sim.log", off_log)

test.obj_dir += "_on"
os.makedirs(test.obj_dir, exist_ok=True)
for index, flag in enumerate(test.verilator_flags):
    if flag == '-Mdir':
        test.verilator_flags[index + 1] = test.obj_dir
test.stats = test.obj_dir + "/V" + test.name + "__stats.txt"

test.compile(verilator_flags2=['--binary', '--opt-activity', '--opt-activity-group', '1',
                              '--stats'])
test.execute()
on_log = test.obj_dir + "/sim_on.log"
shutil.copyfile(test.obj_dir + "/vlt_sim.log", on_log)


def read_checksum(filename):
    with open(filename, encoding='utf-8') as fh:
        for line in fh:
            if line.startswith('SUM '):
                return line
    return ''


if read_checksum(off_log) != read_checksum(on_log):
    test.error("Activity on/off simulation checksum mismatch")

if not test.vltmt:
    test.file_grep(test.stats, r'Activity, Instrumented functions\s+(\d+)', 1)
    test.file_grep(test.stats, r'Activity, Supernodes\s+(\d+)', 4)
    test.file_grep(test.stats, r'Activity, Seed supernodes\s+(\d+)', 3)

test.passes()
