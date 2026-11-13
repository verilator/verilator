#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap
from pathlib import Path
from urllib.parse import unquote_to_bytes

test.scenarios('vlt_all')
test.top_filename = 't/t_cover_expr.v'
test.compile(verilator_flags2=[
    '--coverage-expr', '--coverage-per-instance', '--debug --debugi 0 --no-dump-tree'
])
test.execute()

samples = ('record', '(record', 'overlay', '^cyc[2:0]', '$unsigned(t2)', 'lane == 0')
records = []
for line in Path(test.coverage_filename).read_text(encoding='utf-8').splitlines():
    if not line.startswith('C '):
        continue
    encoded, hits = line[3:].rsplit("' ", 1)
    fields = dict(field.split('\x02', 1) for field in encoded.split('\x01')[1:])
    if fields['t'] != 'expr':
        continue
    if 'Es' not in fields:
        # A let expansion can put operands outside the expression at its call site.
        assert 'Et' not in fields, fields
        records.append(f"{fields['o']} | result={fields['Er']} | {fields['h']} | {hits}\n")
        continue
    source = unquote_to_bytes(fields['Es'])
    version, result, *terms = fields['Et'].split()
    assert version == '1' and result == fields['Er'] and terms, fields
    for term in terms:
        begin, end, bit, value = term.split(':')
        begin, end = int(begin), int(end)
        assert 0 <= begin < end <= len(source), fields
        assert int(bit) >= -1 and value in ('0', '1', 'u'), fields
        source[begin:end].decode('utf-8')
    if source.decode('utf-8').startswith(samples):
        records.append(f"{fields['Es']} | {fields['Et']} | {fields['h']} | {hits}\n")

output = Path(test.obj_dir) / 'terms.out'
output.write_text(''.join(sorted(records)), encoding='utf-8')
test.files_identical(str(output), test.golden_filename)

# Merging must preserve source metadata as part of each bucket's identity.
test.run(cmd=[
    os.environ['VERILATOR_ROOT'] + '/bin/verilator_coverage', '--write',
    test.obj_dir + '/merged.dat', test.coverage_filename
],
         verilator_run=True)
test.files_identical(test.coverage_filename, test.obj_dir + '/merged.dat')

test.passes()
