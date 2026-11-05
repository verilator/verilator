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
lib_srcs = ["t/t_precompiled_lib/pkg_only.sv"]

test.run(cmd=[
    os.environ["VERILATOR_ROOT"] + "/bin/verilator", "--cc", "--build", "--no-timing", "--no-std",
    "--precompiled-create", "--prefix", "Vlib", "-Mdir", lib_dir, *lib_srcs
],
         verilator_run=True)

test.compile(verilator_flags2=["--binary", "--timing", "--link", lib_dir + "/Vlib.sv", *lib_srcs])

test.execute(check_finished=True)

# The library uses no timing, so the consumer needs no dynamic trigger scheduler
test.file_grep_not(test.obj_dir + "/" + test.vm_prefix + "___024root.h", r"__VdynSched")

test.passes()
