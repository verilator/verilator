#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('vltmt')

flags = ["--cuda-batch"]


def sorted_output(copies):
    with open(test.run_log_filename, encoding="utf8") as fh:
        lines = sorted(line for line in fh if line[:2] in ("a ", "b ", "c "))
    with open(test.golden_filename, encoding="utf8") as fh:
        golden = fh.readlines()
    if lines != sorted(golden * copies):
        test.error("Output of " + str(copies) + " copies differs from " + test.golden_filename)


if not test.have_gpu:
    test.compile(threads=2,
                 verilator_flags2=["--exe", "--main", "--timing"] + flags,
                 verilator_make_gmake=False)
    test.file_grep_any(test.glob_some(test.obj_dir + "/*.cu"), r'vlCudaBatchResidentKernel')
    test.passes()
else:
    test.compile(threads=2, verilator_flags2=["--binary"] + flags)

    test.execute()
    sorted_output(1)

    test.execute(run_env="VERILATOR_CUDA_BATCH_COPIES=64")
    sorted_output(64)

    test.passes()
