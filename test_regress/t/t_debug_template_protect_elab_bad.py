#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2027 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('vlt')

if not test.have_dev_asan_writes:
    test.skip("Needs a build configured with --enable-dev-asan=writes")

# Elaborating an unseparated template through V3Param reports writes.
test.lint(verilator_flags2=["--debug-template-protect"], fails='any')
test.file_grep(test.compile_log_filename, r'ERROR: AddressSanitizer: use-after-poison')
test.file_grep(test.compile_log_filename, r'WRITE of size')
test.file_grep(test.compile_log_filename, r'V3Param::param')

# Recover across fold/delete to exercise forgetLockedNode() and ParamTop unlock.
test.setenv("ASAN_OPTIONS", "detect_leaks=0:halt_on_error=0")
test.lint(verilator_flags2=["--debug-template-protect", "--no-debug-leak"])
test.file_grep(test.compile_log_filename, r'ERROR: AddressSanitizer: use-after-poison')
test.file_grep(test.compile_log_filename, r'WRITE of size')
test.file_grep(test.compile_log_filename, r'V3Param::param')

test.passes()
