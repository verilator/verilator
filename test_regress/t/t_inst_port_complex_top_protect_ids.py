#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('vlt_all')
test.top_filename = 't/t_inst_port_complex_top.v'

for filename in (glob.glob(test.obj_dir + '/*_PS*.cpp') + glob.glob(test.obj_dir + '/*_PS*.h') +
                 glob.glob(test.obj_dir + '/*.d')):
    test.unlink_ok(filename)

test.compile(
    make_flags=['VM_PARALLEL_BUILDS=1'],
    verilator_flags2=['--cc', '--protect-ids', '--protect-key', 'SECRET_KEY'])

test.passes()
