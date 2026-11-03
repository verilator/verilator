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
test.pli_filename = "t/t_vpi_dump.cpp"

test.compile(make_top_shell=False,
             make_main=False,
             make_pli=True,
             verilator_flags2=[
                 "--exe --vpi --timing --public-flat-rw --no-l2name --output-split-cfuncs 32",
                 test.pli_filename, "t/TestVpiMain.cpp"
             ],
             make_flags=['CPPFLAGS_ADD=-DVL_NO_LEGACY'])

test.file_grep(test.obj_dir + "/" + test.vm_prefix + "__Syms.h",
               r'::VerilatedScope\* __Vscopeps\[')

# Each file declares the tables it references once.
files = test.glob_some(test.obj_dir + "/" + test.vm_prefix + "__Syms*.cpp")
declaration = r'^extern const (?:Vl\w+|void\* const) (\w+)\[\];$'
test.file_grep_any(files, declaration)
for filename in files:
    names = re.findall(declaration, test.file_contents(filename), re.MULTILINE)
    assert len(names) == len(set(names)), f"Duplicate table declaration in {filename}"
    for name in names:
        test.file_grep(filename, r'[(,] *' + name + r'[,)]')

test.execute(use_libvpi=True, expect_filename=test.golden_filename)

test.passes()
