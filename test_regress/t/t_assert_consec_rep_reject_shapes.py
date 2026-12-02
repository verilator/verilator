#!/usr/bin/env python3
# DESCRIPTION: Verilator: Reject-sink whitelist shape coverage

import vltest_bootstrap

test.scenarios('vlt')
test.lint(verilator_flags2=['--assert --lint-only'])
test.passes()
