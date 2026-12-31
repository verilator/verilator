#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import re
import vltest_bootstrap

test.scenarios('simulator')

test.compile(verilator_flags2=['--binary'])

# Verify the unrelated process::self() caller and unrelated wait_ready() caller
# do not emit flushDeferredAsserts() or setDeferredAssertFlush()
cpp_chunks = []
for f in test.glob_some(test.obj_dir + "/*.cpp"):
    with open(f, encoding="utf-8") as fh:
        cpp_chunks.append(fh.read())
cpp_all = "\n".join(cpp_chunks)
coros = re.findall(r"VlCoroutine\s+(\w+)\(([^)]*)\)\s*\{(.*?)\n\}", cpp_all, re.S)
funcs = {name: body for name, _, body in coros}

own_wait_funcs = [
    (params, body) for _, params, body in coros
    if re.search(r"own_wait_done\s*=", body)
]
if len(own_wait_funcs) != 1:
    test.error(f"Expected 1 own-wait coroutine, found {len(own_wait_funcs)}")
if ("VlProcess" in own_wait_funcs[0][0] or "vlProcess" in own_wait_funcs[0][1]
        or "setDeferredAssertFlush" in own_wait_funcs[0][1]
        or "flushDeferredAsserts" in own_wait_funcs[0][1]):
    test.error("Own-event-control process should flush inline without VlProcess or callback")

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
if "setDeferredAssertFlush" in woke_funcs[0] or "flushDeferredAsserts" in woke_funcs[0]:
    test.error("Unrelated wait_ready() caller should not emit deferred assert flush calls")

test.execute()
test.passes()
