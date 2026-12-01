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

test.compile(verilator_flags2=["--binary", "--trace-vcd", "-Wno-MULTITOP"])


def dumped(filename):
    """The hierarchical names of the signals in a VCD file"""
    scopes = []
    names = []
    with open(filename, 'r', encoding="latin-1") as vcd_fh:
        for line in vcd_fh:
            if m := re.match(r'\s*\$scope \S+ (\S+) \$end', line):
                scopes.append(m.group(1))
            elif re.match(r'\s*\$upscope', line):
                scopes.pop()
            elif m := re.match(r'\s*\$var \S+ +\d+ \S+ (\S+)', line):
                names.append('.'.join(scopes + [m.group(1)]))
    return names


# Run each $dumpvars form alone, and list what it dumps
out_filename = test.obj_dir + "/dumped.log"
with open(out_filename, 'w', encoding="utf8") as fh:
    for form, stmt in re.findall(r'(\d+): (\$dumpvars.*;)', test.file_contents(test.top_filename)):
        test.execute(all_run_flags=["+form=" + form])
        fh.write(stmt + "\n")
        for name in dumped(test.trace_vcd_filename):
            fh.write("  " + name + "\n")

test.files_identical(out_filename, test.golden_filename)

test.passes()
