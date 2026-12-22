#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('vltmt')

test.compile(v_flags2=[test.pli_filename], verilator_flags2=["--binary", "--stats"])

# Grep for 7xxxxx (500000 (dpii_cost_fn) + 200000 (dpii_cost_task) + logic)
test.file_grep(test.stats, r"MTask graph, final, total graph cost\s+7\d{5}\n")
# The awaited import is the first await in 'initial', so its cost counts
# Grep for 3xxxxx (300000 (dpii_await_task) + logic)
test.file_grep(test.stats, r"Size of eval, instr - 'initial', emitc\s+3\d{5}\n")

test.execute()

test.passes()
