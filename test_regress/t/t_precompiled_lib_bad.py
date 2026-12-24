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

test.lint(fails=True,
          verilator_flags2=[
              "--link t/t_precompiled_lib/bad.sv", "--link t/t_precompiled_lib/bad_dup.sv",
              "--no-timing"
          ])

# Message includes the running version
filtered = test.obj_dir + "/filtered.log"
with open(test.compile_log_filename, 'r', encoding="latin-1") as ifh, \
     open(filtered, 'w', encoding="latin-1", newline="\n") as ofh:
    for line in ifh:
        ofh.write(re.sub(r"(version is ')Verilator[^'\n]+", r"\1Verilator ###", line))

test.files_identical(filtered, test.golden_filename, is_logfile=True)

test.passes()
