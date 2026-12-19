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

lib_dir = test.obj_dir + "/lib"
lib_srcs = [
    "t/t_precompiled_lib/sched_pkg.sv", "t/t_precompiled_lib/timing_pkg.sv",
    "t/t_precompiled_lib/dyn_pkg.sv", "t/t_precompiled_lib/event_pkg.sv"
]

test.run(cmd=[
    os.environ["VERILATOR_ROOT"] + "/bin/verilator", "--cc", "--build", "--timing",
    "--precompiled-create", "--prefix", "Vlib", "-Mdir", lib_dir, *lib_srcs
],
         verilator_run=True)

test.compile(verilator_flags2=["--binary", "--link", lib_dir + "/Vlib.sv", *lib_srcs])

test.execute(check_finished=True)

test.passes()
