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

# A library using none of timing, events, or classes, linked next to one using all of them
plain_dir = test.obj_dir + "/plain"
plain_srcs = ["t/t_precompiled_lib/pkg_only.sv"]
timed_dir = test.obj_dir + "/timed"
timed_srcs = [
    "t/t_precompiled_lib/sched_pkg.sv", "t/t_precompiled_lib/dyn_pkg.sv",
    "t/t_precompiled_lib/event_pkg.sv"
]

test.run(cmd=[
    os.environ["VERILATOR_ROOT"] + "/bin/verilator", "--cc", "--build", "--no-timing", "--no-std",
    "--precompiled-create", "--prefix", "Vplain", "-Mdir", plain_dir, *plain_srcs
],
         verilator_run=True)

test.run(cmd=[
    os.environ["VERILATOR_ROOT"] + "/bin/verilator", "--cc", "--build", "--timing",
    "--precompiled-create", "--prefix", "Vtimed", "-Mdir", timed_dir, *timed_srcs
],
         verilator_run=True)

test.file_grep(plain_dir + "/Vplain.sv", r'precompiled_lib_flags \*/')
test.file_grep(timed_dir + "/Vtimed.sv",
               r'precompiled_lib_flags timing,classes,events.*delay_scheduler')

test.compile(verilator_flags2=[
    "--binary", "--timing", "--link", plain_dir + "/Vplain.sv", "--link", timed_dir +
    "/Vtimed.sv", *plain_srcs, *timed_srcs
])

test.execute(check_finished=True)

test.passes()
