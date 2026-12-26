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

test.compile(verilator_flags2=['--cc', '--public-flat-rw', '--trace-vcd'])

# Top-level explicit ports must use their external names, never __Vport* proxies
test.file_grep(test.obj_dir + '/' + test.vm_prefix + '.h', r'VL_IN8\(&a,3,0\)')
test.file_grep(test.obj_dir + '/' + test.vm_prefix + '.h', r'VL_OUT8\(&y,3,0\)')
test.file_grep(test.obj_dir + '/' + test.vm_prefix + '.h', r'VL_INOUT8\(&p,3,0\)')
test.file_grep(test.obj_dir + '/' + test.vm_prefix + '__RtmdHierTable__0__Slow.cpp', r'Var\{"a",')
test.file_grep(test.obj_dir + '/' + test.vm_prefix + '__RtmdHierTable__0__Slow.cpp', r'Var\{"y",')
test.file_grep(test.obj_dir + '/' + test.vm_prefix + '__RtmdHierTable__0__Slow.cpp', r'Var\{"p",')
for fname in sorted(test.glob_some(test.obj_dir + '/' + test.vm_prefix + '*.h')
                    + test.glob_some(test.obj_dir + '/' + test.vm_prefix + '*.cpp')):
    test.file_grep_not(fname, r'__Vport')

test.passes()
