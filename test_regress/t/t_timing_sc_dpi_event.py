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

if not test.have_sc:
    test.skip("No SystemC installed")

if re.search(r'clang', test.cxx_version) and 'SC_CPLUSPLUS' not in os.environ.get(
        'SYSTEMC_CXX_FLAGS', ''):
    test.skip("Known clang bug on ubuntu-26.04; "
              "set SYSTEMC_CXX_FLAGS=-DSC_CPLUSPLUS=201703L in environment")

test.compile(make_main=False, verilator_flags2=["-sc --exe --timing", test.pli_filename])

test.execute()

test.passes()
