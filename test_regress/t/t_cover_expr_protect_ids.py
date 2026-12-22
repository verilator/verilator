#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap
from xml.etree import ElementTree

test.scenarios('vlt_all')

test.compile(verilator_flags2=['--coverage-expr', '--protect-ids', '--protect-key', 'secret'])
test.execute()

id_map = ElementTree.parse(test.obj_dir + '/' + test.vm_prefix + '__idmap.xml')
assert any(entry.get('to') == '<' for entry in id_map.getroot())
assert any(entry.get('to') == 'secret_index' for entry in id_map.getroot())

for filename in test.glob_some(test.obj_dir + '/*.[ch]*') + [test.coverage_filename]:
    test.file_grep_not(filename, r'secret_')
test.file_grep_count(test.coverage_filename, r"^C .*' [1-9][0-9]*$", 6)
test.file_grep(test.coverage_filename, r'\x01Er\x020\x01')
test.file_grep(test.coverage_filename, r'\x01Er\x021\x01')
test.file_grep_not(test.coverage_filename, r'\x01E[st]\x02')

test.passes()
