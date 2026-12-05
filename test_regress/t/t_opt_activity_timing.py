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

test.compile(verilator_flags2=['--binary', '--timing', '--opt-activity', '--stats'])

test.execute()

test.file_grep(test.stats, r'Activity, Supernodes\s+(\d+)', 1)
# The coroutine-written input must make the group a seed, not register-gated
test.file_grep(test.stats, r'Activity, Seed supernodes\s+(\d+)', 1)
test.file_grep(test.stats, r'Activity, Register-gated supernodes\s+(\d+)', 0)

test.passes()
