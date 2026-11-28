#!/usr/bin/env python3
# DESCRIPTION: Verilator: coverage_off excludes FSM coverage
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('simulator')

test.compile(verilator_flags2=['--cc', '--coverage-fsm'])

test.execute()

test.file_grep_not(test.compile_log_filename, r"FSMMULTI|COVERIGN")
test.file_grep_not(test.obj_dir + "/coverage.dat", r"t\.off_state::")
test.file_grep_not(test.obj_dir + "/coverage.dat", r"t\.inner_off_state::")
test.file_grep_not(test.obj_dir + "/coverage.dat", r"t\.off_if_state::")
test.file_grep_not(test.obj_dir + "/coverage.dat", r"t\.off_combo_q::")
test.file_grep_not(test.obj_dir + "/coverage.dat", r"t\.reg_off_combo_q::")
test.file_grep_not(test.obj_dir + "/coverage.dat", r"t\.off_combo_if_q::")
test.file_grep_not(test.obj_dir + "/coverage.dat", r"t\.reg_off_combo_if_q::")
test.file_grep_not(test.obj_dir + "/coverage.dat", r"t\.multi_off_state::")
test.file_grep(test.obj_dir + "/coverage.dat", r"t\.on_state::S_IDLE")
test.file_grep(test.obj_dir + "/coverage.dat", r"t\.on_state::S_IDLE->S_RUN")
test.file_grep(test.obj_dir + "/coverage.dat", r"t\.on_if_state::I_IDLE")
test.file_grep(test.obj_dir + "/coverage.dat", r"t\.on_combo_q::C_IDLE")
test.file_grep(test.obj_dir + "/coverage.dat", r"t\.on_combo_if_q::CI_IDLE")
test.file_grep(test.obj_dir + "/coverage.dat", r"t\.multi_on_state::M_IDLE")

test.passes()
