# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0


def run(test, *, verilator_flags2=()):
    variant, mode = test.parse_name(r"t_trace_dumpvars_dyn_(0|1)_(cc|sc)")

    if mode == "sc" and not test.have_sc:
        test.skip("No SystemC installed")

    # All test use the same SV file
    test.top_filename = "t/t_trace_dumpvars_dyn.v"
    # Any variations after the format name must yield the exact same trace
    test.golden_filename = test.py_filename.rpartition(mode)[0] + mode + ".$VERILATOR_FORMAT.out"

    flags = [
        f"--{mode}", "--exe", "--trace-fst", "--trace-saif", "--trace-vcd",
        "t/t_trace_dumpvars_dyn.cpp"
    ]
    match variant:
        case "0":
            flags.extend(["-CFLAGS", "-DTEST_VARIANT_0"])
        case "1":
            flags.extend(["-CFLAGS", "-DTEST_VARIANT_1"])
    flags.extend(verilator_flags2)

    # Run test
    test.compile(make_main=False, verilator_flags2=flags)

    test.execute()

    test.trace_identical(test.trace_filename, test.golden_filename)

    if variant == "1":
        # Only sub1b has enough depth for its three sub2 instances.
        vcd = test.expand_filename(test.trace_filename, "vcd")
        test.file_grep_count(vcd, r"^\s*\$scope module sub2", 3)

    test.passes()
