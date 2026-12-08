#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('vlt')
test.top_filename = "t/t_EXAMPLE.v"

if not test.have_dev_asan_writes:
    test.skip("Needs a build configured with --enable-dev-asan=writes")

# A write to a locked template reports
test.lint(verilator_flags2=[
    "--debug-self-test", "--debug-template-protect", "--debug-template-protect-write",
    "--debug-exit-parse"
],
          fails='any')

test.file_grep(test.compile_log_filename, r'ERROR: AddressSanitizer: use-after-poison')
test.file_grep(test.compile_log_filename, r'WRITE of size')

test.passes()
