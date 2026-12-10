# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0


def run(test, *, cmake=False, verilator_flags2=()):
    # basic intentionally keeps each trace format as a separate run, so its covered
    mode, fmt = test.parse_name(r"t_trace_basic_(cc|sc)_([a-z]+)")

    if mode == "sc" and not test.have_sc:
        test.skip("No SystemC installed")

    # All test use the same SV file
    test.top_filename = "t/t_trace_basic.v"
    # Any variations after the format name must yield the exact same trace
    test.golden_filename = test.py_filename.rpartition(fmt)[0] + fmt + ".out"

    flags = [
        f"--{mode}",
        f"--trace-{fmt}",
    ]
    if mode == "sc":
        flags.append("+define+SYSTEMC")
    flags.extend(verilator_flags2)

    # Run test
    test.compile(verilator_flags2=flags,
                 verilator_make_gmake=not cmake,
                 verilator_make_cmake=cmake)

    test.execute()

    test.trace_identical(test.trace_expand_filename(fmt), test.golden_filename)

    if fmt == "vcd":
        # IEEE 1800-2023 21.7.2.2, vector values may omit redundant leading zeros
        test.file_grep_not(test.trace_vcd_filename, r'^b0[01xz]')

    test.passes()
