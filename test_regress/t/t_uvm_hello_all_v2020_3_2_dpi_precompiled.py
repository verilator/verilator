#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.priority(50)
test.scenarios('vlt')
test.top_filename = 't/t_uvm_hello.v'
test.pli_filename = "t/uvm/v2020_3_2/dpi/uvm_dpi.cc"

if test.have_dev_gcov:
    test.skip("Test suite intended for full dev coverage without needing this test")

lib_dir = test.obj_dir + "/uvm"

# Needs -Wno-SYMRSVDWORD, it uses a member named 'typename'
# Normal uvm builds don't need it, as the class is deleted before it triggers
test.run(cmd=[
    os.environ["VERILATOR_ROOT"] + "/bin/verilator", "--cc", "--timing", "--build",
    test.build_jobs_groups, "--CFLAGS -O0", "-Wall", "-Wno-SYMRSVDWORD", "--precompiled-create",
    "--prefix", "Vuvm", "-Mdir", lib_dir, "+incdir+t/uvm", "t/uvm/uvm_pkg_all_v2020_3_2_dpi.svh"
],
         verilator_run=True)

test.compile(v_flags2=[
    "--binary",
    test.build_jobs_groups,
    "--vpi",
    "--CFLAGS -O0",
    "-Wall",
    "--link",
    lib_dir + "/Vuvm.sv",
    "+incdir+t/uvm",  #
    "t/uvm/uvm_pkg_all_v2020_3_2_dpi.svh",
    test.pli_filename
])

test.execute(all_run_flags=['' if test.verbose else '+UVM_NO_RELNOTES'])

test.file_grep(test.run_log_filename, r'UVM TEST PASSED')

test.passes()
