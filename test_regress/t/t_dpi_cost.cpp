// -*- mode: C++; c-file-style: "cc-mode" -*-
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

#include <svdpi.h>

extern "C" int dpii_cost_fn(int a) { return a; }
extern "C" int dpii_cost_task(int) { return 0; }
extern "C" int dpii_await_task() { return 0; }
