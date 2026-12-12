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

if not test.have_solver:
    test.skip("No constraint solver installed")

lib_dir = test.obj_dir + "/lib"
lib_srcs = ["t/t_precompiled_lib/constraints.sv", "t/t_precompiled_lib/dump.sv"]
dump_flags = ["--dumpi-tree 9 --dumpi-tree-json 9 --no-json-ids --no-skip-identical"]

test.run(cmd=[
    os.environ["VERILATOR_ROOT"] + "/bin/verilator", "--cc", "--build", "--timing",
    "--precompiled-create", "--prefix", "Vlib", "-Mdir", lib_dir, *dump_flags, *lib_srcs
],
         verilator_run=True)

test.compile(verilator_flags2=["--binary", "--link", lib_dir + "/Vlib.sv", *dump_flags, *lib_srcs])

test.execute(check_finished=True)

test.passes()
