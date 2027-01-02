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

test.lint(fails=True, verilator_flags2=['-Wno-USERFATAL'], expect_filename=test.golden_filename)

test.passes()

# $error and $fatal statements in constant expression contexts currently cannot be fully silenced.
# An artificial $stop is inserted after them which causes a compilation error.
# This test makes sure that the message itself is suppressed.
