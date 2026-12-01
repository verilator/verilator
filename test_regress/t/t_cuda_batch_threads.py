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

test.top_filename = "t/t_cuda_batch_basic.v"

flags = ["--cuda-batch"]

if not test.have_gpu:
    test.compile(threads=2,
                 verilator_flags2=["--exe", "--main", "--timing"] + flags,
                 verilator_make_gmake=False)
    test.file_grep_any(test.glob_some(test.obj_dir + "/*.cu"), r'vlCudaBatchResidentKernel')
    test.passes()
else:
    test.compile(threads=2, verilator_flags2=["--binary"] + flags)

    test.execute()

    test.execute(run_env="VERILATOR_CUDA_BATCH_COPIES=3")

    test.passes()
