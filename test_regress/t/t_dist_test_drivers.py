#!/usr/bin/env python3
# DESCRIPTION: Verilator: Check every .v file has a driver
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('dist')

# .v files with no driver that are known to be unreferenced, and why:
#   t_assert_ctl_unsup.v - orphaned test with no driver; drop this entry
#   once the file is removed from the tree.
TEST_DRIVERS_EXEMPT = r't_assert_ctl_unsup\\.v$'


def get_source_files():
    git_files = test.run_capture("cd " + test.root + " && git ls-files")
    if test.verbose:
        print("MF " + git_files)
    files = {}
    for filename in git_files.split():
        if filename == '':
            continue
        files[filename] = True
    return files


#####

if not os.path.exists(test.root + "/.git"):
    test.skip("Not in a git repository")

files = get_source_files()

# Only top-level .v files are tests with drivers. Subdirectories hold
# library files used by a parent test (e.g. t_config_libmap/m1.v,
# t_hier_block_import/t_hier_block_import_subA.v), not standalone tests.
verilog_files = sorted(
    filename for filename in files
    if re.search(r'test_regress/t/[^/]+\\.v$', filename)
)

# A .v file has a driver when a same-named test driver exists, or when
# another file under test_regress/t names it. The name need not match the
# driver: a test may pass the file to the compiler, list it in a .vc file,
# instantiate its module from another .v file, or build its name from
# parts, so any mention counts. A mention must match the whole stem: a
# file that only mentions a longer name starting with the stem (e.g.
# t_foo_bar for t_foo.v) does not count.
need = {}
for filename in verilog_files:
    stem = os.path.basename(filename)[:-2]
    if re.search(TEST_DRIVERS_EXEMPT, filename):
        continue
    if 'test_regress/t/' + stem + '.py' in files:
        continue
    need[stem] = filename

# Any file under test_regress/t can point at a .v file: test drivers,
# Verilog sources, file lists, lint waivers, include files (.vi), build
# files (.mk), C++ module files (.cppm/.ixx) and the rest. Only expected
# outputs (.out) are not drivers, so a mention there does not count.
for filename in sorted(files):
    if not need:
        break
    if not filename.startswith('test_regress/t/'):
        continue
    if os.path.splitext(filename)[1] == '.out':
        continue
    path = os.path.join(test.root, filename)
    if not os.path.exists(path):  # git file might be deleted but not yet staged
        continue
    contents = test.file_contents(path)
    for stem in list(need):
        if need[stem] == filename:
            continue
        if re.search(r'\\b' + re.escape(stem) + r'\\b', contents):
            del need[stem]

for stem in sorted(need):
    test.error_keep_going(need[stem] + ": No driver references this .v file")

test.passes()
