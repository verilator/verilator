#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2024 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('dist')

Messages = {}
Outputs = {}
Suppressed = {}
Used_Suppressed = {}

for s in [
        # Cannot hit, and comment as to why
        # Instead of adding here, consider adding a LCOV_EXCL_LINE/START/STOP to the sources on the message
        '$VERILATOR_ROOT needs to be in environment',  # Would need special ./configure and build
        '%s: Unsupported vltype (%d)',  # Earlier error or dead code
        '--pipe-filter protocol error, unexpected:',  # Not tested, rarely used
        '--pipe-filter returned bad status',  # Not tested, rarely used
        '--pipe-filter: stdin/stdout closed before pipe opened',  # Not tested, rarely used
        '--pipe-filter: write to closed file',  # Not tested, rarely used
        'Assigned pin is neither input nor output',  # Instead earlier error
        'Assignment pattern with no members',  # Earlier error or dead code
        'Can\'t find varpin scope of',  # Earlier error or dead code
        'Circular logic when ordering code (non-cutable edge loop)',  # Earlier error or dead code
        'Define missing argument \'',  # Instead get Define passed too many arguments
        'Define or directive not defined: `',  # Instead V3ParseImp will warn
        'Expected data type, not a',  # Earlier error or dead code
        'Expecting define formal arguments. Found:',  # Instead define syntax error
        'File not found:',  # Earlier error or dead code
        'Forward typedef used as class/package does not resolve to class/package:',  # Earlier error or dead code
        'Invalid reference: Process might outlive variable',  # Earlier error or dead code
        'Need $SYSTEMC_INCLUDE in environment or when Verilator configured,',  # Would need ./configure
        'Parameter type variable isn\'t a type: Param',  # Earlier error or dead code
        'Running subcommands is not supported on this platform:',  # Only hit on e.g. wasm
        'Slices of arrays in assignments have different unpacked dimensions,',  # Instead V3Width error
        'Symbol matching',  # Earlier error or dead code
        'Syntax error: Range \':\', \'+:\' etc are not allowed in the instance',  # Instead get syntax error
        'Thread scheduler is unable to provide requested',  # Earlier error or dead code
        'Unsupported RHS tristate construct:',  # Earlier error or dead code
        'Unsupported or syntax error: Unsized range in instance or other declaration',  # Earlier error or dead code
        'Unsupported pullup/down (weak driver) construct.',  # Earlier error or dead code
        'Unsupported tristate construct (not in propagation graph):',  # Earlier error or dead code
        'Unsupported tristate port expression:',  # Earlier error or dead code
        'Unsupported: $bits for queue',  # Earlier error or dead code
        'Unsupported: 4-state numbers in this context',  # Earlier error or dead code
        'Unsupported: Assignments with signal strength with LHS of type:',  # Earlier error or dead code
        'Unsupported: Concatenation to form',  # Earlier error or dead code
        'Unsupported: Creating tristate signal not underneath a module:',  # Earlier error or dead code
        'Unsupported: Non-constant default value in missing argument',  # Earlier error or dead code
        'Unsupported: Only one PSL clock allowed per assertion',  # Earlier error or dead code
        'Unsupported: Slice of non-constant bounds',  # Earlier error or dead code
        'Unsupported: [] dimensions',  # Earlier error or dead code
        'Unsupported: don\'t know how to deal with',  # Earlier error or dead code
        'Unsupported: extern constraint definition with class-in-class',  # Earlier error or dead code
        'dynamic new() not expected in this context (expected under an assign)',  # Instead get syntax error
        'exited with',  # Is hit; driver.py filters out
        'expected non-complex non-double',  # V3Width warns and repairs earlier
        'loading non-variable',  # Instead 'storing to parameter' or syntax error
        'loading other than unpacked-array variable',  # Earlier error or dead code
        'loading other than unpacked/dynamic/associative-array variable',  # Earlier error or dead code
]:
    Suppressed[s] = True


def read_messages():
    for filename in (test.glob_some(test.root + "/src/*") +
                     test.glob_some(test.root + "/include/*")):
        if not os.path.isfile(filename):
            continue
        if '#' in filename:
            continue
        with open(filename, 'r', encoding="utf8") as fh:
            lineno = 0
            statement = ""
            statement_lineno = 0
            excl = False
            excl_next = False

            for origline in fh:
                line = origline
                lineno += 1

                excl = excl_next
                if 'LCOV_EXCL_START' in line:
                    excl = True
                    excl_next = True
                if 'LCOV_EXCL_STOP' in line:
                    excl_next = False  # Reenables coverage on next line, not this one
                if 'LCOV_EXCL_LINE' in line:
                    excl = True
                if excl:
                    statement = ""
                    continue

                if re.match(r'^\s*//', line):
                    continue
                if re.match(r'^\s*/\*', line):
                    continue
                # print(('C ' if (statement != "") else 'L') + line)

                line = re.sub(r'\\n', '', line)
                line = re.sub(r'\s+//.*', '', line)
                line = line.rstrip()

                m = re.search(
                    r'\b((v3error|v3warn|v3fatal|BBUNSUP|VL_FATAL|VL_FATAL_MT|VL_SVDPI_WARN_|VL_WARN|VL_WARN_MT|VL_VPI_ERROR_|VL_VPI_WARNING_)\b.*)',
                    line)
                if m:
                    statement = m.group(1)
                    statement_lineno = lineno

                if statement == "":
                    continue
                statement += line

                if ');' not in statement:
                    continue  # Keep reading lines until get end of statement

                if '\\"' in statement:
                    continue  # Parser messes these up

                # print("SSS " + statement)

                m = re.search(r'"([^"]*)"', statement)
                if m:
                    msg = m.group(1)
                    msg = re.sub(r'\s+$', '', msg)
                    msg = re.sub(r'^\s+', '', msg)
                    fileline = filename + ":" + str(statement_lineno)
                    # print("FFFF " + fileline + ": " + msg + "   LL " + statement)
                    Messages[msg] = {}
                    Messages[msg]['fileline'] = fileline
                    Messages[msg]['line'] = statement

                statement = ""

    print("Number of messages = " + str(len(Messages)))


def read_outputs():
    for filename in (test.glob_some(test.root + "/test_regress/t/*.py") +
                     test.glob_some(test.root + "/test_regress/t/*.out") +
                     test.glob_some(test.root + "/docs/gen/*.rst")):
        if "t_dist_warn_coverage" in filename:  # Avoid our own suppressions
            continue
        is_python = re.search(r'\.py$', filename)
        with open(filename, 'r', encoding="latin-1") as fh:
            for line in fh:
                # File suppressions based on magic content
                if re.match(r'^\$version', line):  # Assume it is a VCD file
                    break
                if re.match(r'^# SystemC::Coverage', line):  # Coverage data
                    break
                if re.match(r'^//.*verilator_coverage annotation', line):  # Coverage data
                    break
                if re.match(r'^{"type":"NETLIST"', line):  # JSON
                    break
                if re.match(r'^// *Generated by verilated_saif', line):  # SAIF
                    break
                # Line suppressions
                if is_python and re.match(r'^#', line):  # Assume it is a VCD file
                    continue
                line = line.lstrip().rstrip()
                Outputs[line] = True

    print("Number of outputs = " + str(len(Outputs)))


def check_msg(msg):
    fileline = Messages[msg]['fileline']
    # Fast first - exact match
    for output in Outputs:
        if msg in output:
            # print(fileline+": M '" + msg + "' HIT '" + output)
            return

    # Try regexp, with %s in message changed to .*?
    if re.search(r'%[%a-z]', msg):
        msg_re = re.escape(msg)
        msg_re = re.sub(r'^%[a-z]', r'', msg_re)
        msg_re = re.sub(r'%[a-z]$', r'', msg_re)
        msg_re = re.sub(r'%[a-z]', r'.*?', msg_re)
        msg_re = re.sub(r'%%', r'%', msg_re)
        # print("msg_re='%s'" % (msg_re))
        m = re.compile(msg_re)
        for output in Outputs:
            if re.search(m, output):
                # print(fileline+": M '" + msg + "' HIT '" + output)
                return

    # Some exceptions
    if re.match(r'internal:', msg, re.IGNORECASE):
        return

    line = Messages[msg]['line']
    line = line.lstrip().rstrip()

    if msg in Suppressed:
        Used_Suppressed[msg] = True
        if test.verbose:
            print(fileline + ": Suppressed check for message in source: '" + msg + "'")
    else:
        test.error_keep_going(fileline +
                              ": Missing test_regress/t/*.out test for message in source: '" +
                              msg + "'")
        if test.verbose:
            print("  Line is: " + line)


def check():
    read_messages()
    read_outputs()

    print("Number of suppressions = " + str(len(Suppressed)))
    print("Coverage = %3.1f%%" % (100 - (100 * len(Suppressed) / len(Messages))))
    print()

    print("Checking for v3error/v3warn messages in sources without")
    print("coverage in test_regress/t/*.out:")
    print("(Developers: If a message is impossible to test, consider using")
    print("UASSERT or v3fatalSrc instead of v3error)")
    print()

    for msg in sorted(Messages.keys()):
        check_msg(msg)

    print()
    for msg in sorted(Suppressed.keys()):
        if msg not in Used_Suppressed:
            print("Suppression not used: '" + msg + "'")
    print()


if not os.path.exists(test.root + "/.git"):
    test.skip("Not in a git repository")

check()

test.passes()

# Local Variables:
# compile-command:"./t_dist_warn_coverage.py"
# End:
