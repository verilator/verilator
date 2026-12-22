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
test.top_filename = "t/t_hier_block_type_param.v"

# Setting a type parameter is unsupported, unless told to continue, when the type is passed on
test.compile(verilator_flags2=['--hierarchical', '--bbox-unsup'])

test.execute()

test.file_grep(test.glob_one(test.obj_dir + "/VTest_*__hierParameters.v"),
               r"^typedef logic \[31:0\]\s+TYPE_t;")

test.passes()
