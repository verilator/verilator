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

lib_dir = test.obj_dir + "/lib"
lib_srcs = ["t/t_precompiled_lib/static.sv", "t/t_precompiled_lib/pkg_only.sv"]

test.run(cmd=[
    os.environ["VERILATOR_ROOT"] + "/bin/verilator", "--cc", "--build", "--no-timing",
    "--precompiled-create", "--prefix", "Vlib", "-Mdir", lib_dir, *lib_srcs
],
         verilator_run=True)

test.compile(verilator_flags2=[
    "--binary", "--no-timing", "--hierarchical", "--link", lib_dir + "/Vlib.sv", *lib_srcs
])

# The hierarchical block links the library too, rather than regenerating its code
test.file_grep(test.obj_dir + "/Vsub__hierMkArgs.f", r'"--link" "[^"]*/Vlib.sv"')
if glob.glob(test.obj_dir + "/Vsub/*cls*.h"):
    test.error("Hierarchical block regenerated the library's class 'cls'")

test.execute(check_finished=True)

test.passes()
