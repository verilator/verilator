#!/usr/bin/env python3
# DESCRIPTION: Verilator: Primitive C++ style checker
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2024 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('dist')

TEST_FILENAME_RE = r'test_regress/t/.*\.(c|cpp|cppm|cu|dat|gitattributes|gprof|h|ixx|map|mem|mk|out|pf|py|tree|vc|vh|vlt)$'

# Large files to skip
TEST_NO_CONTENTS_RE = r'\.(dat|gprof|mem|out|tree)$'

TEST_FILENAME_EXEMPT = r't_inst_v2k__sub.vi'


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


def check_pattern(filename, contents, pattern, message):
    lineno = 1
    buf = contents
    while True:
        m = re.match(r'^(.*?)(' + pattern + ')(.*)', buf, re.DOTALL)
        if not m:
            break
        lineno += m.group(1).count("\n")
        ln = m.group(2)
        buf = m.group(3)
        test.error_keep_going(filename + ":" + str(lineno) + ": " + message + ": " + ln)


#####

if not os.path.exists(test.root + "/.git"):
    test.skip("Not in a git repository")

### Must trim output before and after our file list
files = get_source_files()
v_files = {}
v_references = {}

for filename in sorted(files.keys()):
    filename = os.path.join(test.root, filename)
    if not os.path.exists(filename):  # git file might be deleted but not yet staged
        continue
    basename_noext = os.path.splitext(os.path.basename(filename))[0]

    is_verilog = False
    if re.search(r'test_regress/t/.*\.py$', filename):
        # .py assumes no top_filename overrides it
        v_references[basename_noext] = filename
    elif re.search(r'test_regress/t/[^/]*\.s?vh?$', filename):
        # Verilog
        is_verilog = True
        v_files[basename_noext] = filename

    if not re.search(r'test_regress/t/.*(\.v|\.py)$', filename):
        if (re.search(r'test_regress/t/[^/]*$', filename)
                and not re.search(TEST_FILENAME_RE, filename)
                and not re.search(TEST_FILENAME_EXEMPT, filename)):
            if re.search(r'\.sv', filename):
                test.error_keep_going(filename + ": Strange filename extension, use .v not .sv")
            else:
                test.error_keep_going(filename + ": Strange filename extension, should match '" +
                                      TEST_FILENAME_RE + "'")

    if re.search(TEST_NO_CONTENTS_RE, filename):
        continue

    contents = test.file_contents(filename)

    # Look for all words, not just .v as Verilator resolves module names
    for m in re.finditer(r'[a-zA-Z_0-9]+', contents):
        word = m.group(0)
        v_references[word] = filename

    if is_verilog:
        check_pattern(
            filename, contents, r'`check[a-z]+\([^\n]*?\brandomize\b',
            "check macros have side effects, suggest assign to randomize_result variable and check that"
        )

for basename_noext in sorted(v_files.keys()):
    if basename_noext not in v_references:
        test.error_keep_going(v_files[basename_noext] +
                              ": Verilog file has no .py driver using it")

test.passes()
