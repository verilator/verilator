#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This file ONLY is placed under the Creative Commons Public Domain.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: CC0-1.0

import vltest_bootstrap

test.scenarios('vltmt')
test.compile(
    v_flags2=["t/t_dpi_threads_c.cpp --no-threads-coarsen", "-CFLAGS -DVL_THREADS_SERIAL_COST=0"])
test.execute()
test.passes()
