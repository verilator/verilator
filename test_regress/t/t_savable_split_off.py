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
test.top_filename = 't/t_savable.v'

test.compile(v_flags2=["--savable", "--output-split-cfuncs", "0"])

classes_mk = test.obj_dir + "/" + test.vm_prefix + "_classes.mk"
test.file_grep(classes_mk, r"VM_PARALLEL_BUILDS\s*=\s*0")
test.file_grep_not(classes_mk, r"__Vserialize__")
test.file_grep_not(classes_mk, r"__Vdeserialize__")

test.execute()

test.passes()
