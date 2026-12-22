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

test.golden_filename = "t/" + test.name + ".$VERILATOR_FORMAT.out"

test.compile(
    make_main=False,
    verilator_flags2=[
        "--cc",
        "--exe",
        "--trace-fst",
        "--trace-saif",
        "--trace-vcd",
        "t/t_trace_dumpvars_sparse.cpp",
        # Bounds-check std::vector<bool> indexing in the trace runtime
        "-CFLAGS",
        "-D_GLIBCXX_DEBUG",
    ])

test.execute()

test.trace_identical(test.trace_filename, test.golden_filename)

# Waveform comparison ignores empty scopes. Only top and t contain cyc.
vcd = test.expand_filename(test.trace_filename, "vcd")
test.file_grep_count(vcd, r"^\s*\$scope ", 2)
test.file_grep_count(vcd, r"^\s*\$upscope ", 2)

test.passes()
