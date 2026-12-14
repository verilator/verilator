#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('linter')
test.top_filename = "t/t_interface_nested_port_array.v"

# Issue #5066: Nested interface ports through interface arrays
# (e.g., l2.l1[0] where l1 is an interface array inside interface l2).
# Every interface use is elaborated on a copy, but V3LinkDot cannot yet
# resolve the alias for an array element selection through a port and
# reports it as unsupported. This test documents the current behavior and
# should be updated when full support is added.
test.lint(fails=True, expect_filename=test.golden_filename)

test.passes()
