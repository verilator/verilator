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

lib1_dir = test.obj_dir + "/lib1"
lib1_srcs = ["t/t_precompiled_lib/lib.sv", "t/t_precompiled_lib/derived.sv"]
lib2_dir = test.obj_dir + "/lib2"
lib2_srcs = [
    "t/t_precompiled_lib/static.sv", "t/t_precompiled_lib/parameters.sv",
    "t/t_precompiled_lib/override.sv", "t/t_precompiled_lib/type_id.sv",
    "t/t_precompiled_lib/dtype_scope.sv"
]

test.run(cmd=[
    os.environ["VERILATOR_ROOT"] + "/bin/verilator", "--cc", "--build", "--timing",
    "--precompiled-create", "--prefix", "Vlib1", "-Mdir", lib1_dir, *lib1_srcs
],
         verilator_run=True)

test.run(cmd=[
    os.environ["VERILATOR_ROOT"] + "/bin/verilator", "--cc", "--build", "--timing",
    "--precompiled-create", "--prefix", "Vlib2", "-Mdir", lib2_dir, *lib2_srcs
],
         verilator_run=True)

test.compile(verilator_flags2=[
    "--binary", "--link", lib1_dir + "/Vlib1.sv", "--link", lib2_dir +
    "/Vlib2.sv", *lib1_srcs, *lib2_srcs
])

# Library headers come in through the library's syms header only
test.file_grep_not(test.obj_dir + "/" + test.vm_prefix + "__Syms.h", r'#include "Vlib[12]___')

test.execute(check_finished=True)

test.passes()
