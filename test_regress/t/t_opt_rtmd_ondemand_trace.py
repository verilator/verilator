#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import re

import vltest_bootstrap

test.scenarios('vlt_all')
test.golden_filename = "t/t_opt_rtmd_ondemand_trace.$VERILATOR_FORMAT.out"

test.compile(
    make_main=False,
    make_top_shell=False,
    verilator_flags2=[
        "--exe",
        test.pli_filename,
        "--timing",
        "--trace-fst",
        "--trace-saif",
        "--trace-vcd",
        "--stats",
        # Keep the procedures as written in the source
        "-fno-bitblast",
        "-fno-decompose",
        "-fno-dfg",
        "-fno-gate",
    ])

# Each procedure is marked with how it runs, see the header comment there
contents = test.file_contents(test.top_filename)
procs = re.findall(r'^\s*(?:always\w*|initial)\b.*', contents, re.M)
marks = [re.search(r'// (NoOpt|Seq|Comb)$', proc) for proc in procs]
if not all(marks):
    test.error("All procedures must be marked 'NoOpt', 'Seq' or 'Comb'")
kinds = [mark.group(1) for mark in marks]
test.file_grep(test.stats, r'Optimizations, RTMD only comb\s+(\d+)', kinds.count('Comb'))
test.file_grep(test.stats, r'Optimizations, RTMD only seq\s+(\d+)', kinds.count('Seq'))

test.execute()

test.trace_identical(test.trace_filename, test.golden_filename)

test.passes()
