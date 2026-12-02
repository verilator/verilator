#!/usr/bin/env python3
# DESCRIPTION: Verilator: Reject-sink whitelist shape coverage
#
# This file ONLY is placed under the Creative Commons Public Domain.
# SPDX-FileCopyrightText: 2026 Madhusudan Kannan
# SPDX-License-Identifier: CC0-1.0

import vltest_bootstrap

test.scenarios('vlt')
test.lint(verilator_flags2=['--assert'])
test.passes()
