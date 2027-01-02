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

test.scenarios('simulator')

if not test.have_solver:
    test.skip("No constraint solver installed")

test.compile(verilator_flags2=["--binary"])

solver_log = test.obj_dir + '/solver.log'
test.execute(all_run_flags=['+verilator+solver+file+' + solver_log] if test.vlt_all else [])

# Each index of x[y[z[i3]]] is emitted once, so every level adds one array's elements to the
# constraint, rather than a copy of the levels below for each element
if test.vlt_all:
    with open(solver_log, encoding='utf-8') as fh:
        lines = [line.strip() for line in fh]
    sizes = []
    for name in ('i1', 'i2', 'i3'):
        name_re = re.compile(r'\b' + name + r'\b')
        query = next(line for line in lines if line.startswith('(assert') and name_re.search(line))
        sizes.append(len(query))
    if sizes[2] - sizes[1] > 1.5 * (sizes[1] - sizes[0]):
        test.error("Constraint size not linear in the select depth: " + str(sizes))

test.passes()
