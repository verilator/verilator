#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2024 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('simulator')
test.pli_filename = "t/t_vpi_param.cpp"

# same vpi script should work with --public-params instead of inline publics

test.compile(make_top_shell=False,
             make_main=False,
             make_pli=True,
             iv_flags2=["-g2005-sv -D USE_VPI_NOT_DPI"],
             v_flags2=["+define+USE_VPI_NOT_DPI"],
             verilator_flags2=["--exe --vpi --no-l2name", test.pli_filename, "--public-params"])

if test.vlt_all:
    test.file_grep_not(test.obj_dir + "/" + test.vm_prefix + "__Syms__Slow.cpp",
                       r'^extern const [^;=\n]+\[\];$')

test.execute(use_libvpi=True)

test.passes()
