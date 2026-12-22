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

test.scenarios('vlt')

gcc_match = re.match(r'\S+ \(.*?\) (\d+)\.\d+', test.cxx_version)
if gcc_match and int(gcc_match.group(1)) < 12:
    test.skip('Requires GCC 12 or newer for -ftrivial-auto-var-init')

# Fill uninitialized stack variables, so unwritten upper bits are detected
test.compile(verilator_flags2=["--binary", "-CFLAGS", "-ftrivial-auto-var-init=pattern"])

test.execute()

test.passes()
