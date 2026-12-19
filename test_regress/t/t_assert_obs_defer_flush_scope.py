#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import glob
import re
import vltest_bootstrap

test.scenarios('simulator')

test.compile(verilator_flags2=['--binary'])

# Verify Process 1 (process::self() caller) has no flushDeferredAsserts()
# and Process 3 (unrelated wait_ready() caller) passes nullptr with no VlProcess allocation
cpp_chunks = []
for f in glob.glob(test.obj_dir + "/*.cpp"):
    with open(f, encoding="utf-8") as fh:
        cpp_chunks.append(fh.read())
cpp_all = "\n".join(cpp_chunks)
funcs = dict(re.findall(r"VlCoroutine\s+(\w+)\([^)]*\)\s*\{(.*?)\n\}", cpp_all, re.S))

proc_self_funcs = [
    body for body in funcs.values()
    if "std__03A__03Aprocess" in body and "self" in body
]
if len(proc_self_funcs) != 1:
    test.error(f"Expected 1 process::self() coroutine, found {len(proc_self_funcs)}")
if "flushDeferredAsserts" in proc_self_funcs[0]:
    test.error("Unrelated process::self() coroutine should not call flushDeferredAsserts()")

woke_funcs = [
    body for body in funcs.values()
    if "woke" in body and "__VnoInFunc_wait_ready" in body
]
if len(woke_funcs) != 1:
    test.error(f"Expected 1 unrelated wait_ready() caller coroutine, found {len(woke_funcs)}")
if "make_shared<VlProcess>" in woke_funcs[0]:
    test.error("Unrelated wait_ready() caller should not allocate VlProcess")
if "__VnoInFunc_wait_ready(nullptr, vlSymsp)" not in woke_funcs[0]:
    test.error("Unrelated wait_ready() caller should pass nullptr for VlProcess")

test.execute()
test.passes()
