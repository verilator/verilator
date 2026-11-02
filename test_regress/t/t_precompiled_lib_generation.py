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

test.compile(verilator_flags2=["--precompiled-create", "--cc", "--build", "--timing"])

# The version string changes with every build
filtered = test.obj_dir + "/filtered.sv"
with open(test.obj_dir + "/" + test.vm_prefix + ".sv", "r", encoding="latin-1") as ifh, \
     open(filtered, "w", encoding="utf8", newline="\n") as ofh:
    for line in ifh:
        ofh.write(re.sub(r"(precompiled_lib_version ).*", r"\1<version>*/", line))

test.files_identical(filtered, test.golden_filename)

test.passes()
