#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import json

import vltest_bootstrap

test.scenarios('vlt')


def modules(stage):
    filename = test.glob_one(test.obj_dir + '/' + test.vm_prefix + '_*_' + stage + '.tree.json')
    with open(filename, encoding='utf8') as fh:
        return json.load(fh)['modulesp']


def cells(node):
    for children in node.values():
        if isinstance(children, list):
            for child in children:
                if isinstance(child, dict) and 'addr' in child:
                    if child['type'] == 'CELL':
                        yield child
                    yield from cells(child)


def check(case, expected_leaves):
    # Every use, including the top and defaults, elaborates on a clone of its definition.
    originals = {m['addr'] for m in modules('linkinc') if m['type'] == 'MODULE'}
    live = [m for m in modules('param') if not m.get('dead')]
    if originals & {m['addr'] for m in live}:
        test.error(f'{case}: an original module is still live')
    top = next(m for m in live if m['name'] == 't')
    target = {c['name']: c['modp'] for c in cells(top)}
    # Equal requests share a clone, different requests do not.
    if target['omitted'] != target['explicit_default']:
        test.error(f'{case}: default requests do not share a clone')
    if target['changed1'] != target['changed2'] or target['changed1'] == target['omitted']:
        test.error(f'{case}: changed requests do not share their own clone')
    leaves = sum(1 for m in live if m['origName'] == 'leaf')
    if leaves != expected_leaves:
        test.error(f'{case}: expected {expected_leaves} leaf clones, got {leaves}')


for case, flags, expected_leaves in (
    ('default first', [], 2),
    ('override first', ['+define+OVERRIDE_FIRST'], 2),
    ('top -G', ['-GN=11', '+define+EXPECT_E=45'], 3),
):
    test.compile(verilator_flags2=['--binary', '--dump-tree-json', '--no-json-ids', *flags])
    test.execute()
    check(case, expected_leaves)

test.passes()
