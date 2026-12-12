#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('vlt_all')
test.pli_filename = "t/t_precompiled_lib_prof_exec.cpp"

prof_dir = test.obj_dir + "/prof"
prof_srcs = ["t/t_precompiled_lib/dpi_adder.sv"]
plain_dir = test.obj_dir + "/plain"
plain_srcs = ["t/t_precompiled_lib/pkg_only.sv"]

# Built with --prof-exec
test.run(cmd=[
    os.environ["VERILATOR_ROOT"] + "/bin/verilator", "--cc", "--build", "--prof-exec", "--threads",
    "2", "--precompiled-create", "--prefix", "Vprof", "-Mdir", prof_dir, *prof_srcs
],
         verilator_run=True)

# Built without
test.run(cmd=[
    os.environ["VERILATOR_ROOT"] + "/bin/verilator", "--cc", "--build", "--precompiled-create",
    "--prefix", "Vplain", "-Mdir", plain_dir, *plain_srcs
],
         verilator_run=True)

test.compile(verilator_flags2=[
    "--binary", "--prof-exec", "--link", prof_dir + "/Vprof.sv", "--link",
    plain_dir + "/Vplain.sv", *prof_srcs, *plain_srcs, test.pli_filename
],
             threads=(2 if test.vltmt else 1))

test.execute(all_run_flags=[
    "+verilator+prof+exec+start+2",
    " +verilator+prof+exec+window+4",
    " +verilator+prof+exec+file+" + test.obj_dir + "/profile_exec.dat"])  # yapf:disable

test.file_grep(test.obj_dir + "/profile_exec.dat", r"Vprof:dpiimports")

test.passes()
