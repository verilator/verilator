// -*- mode: C++; c-file-style: "cc-mode" -*-
// DESCRIPTION: Verilator: Custom VL_PRINTF for assertion control hoisting test
//
// Force-included (-include) into every C++ compilation, including verilated.cpp.
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Andy Tomlin
// SPDX-License-Identifier: CC0-1.0

#ifndef T_OPT_ASSERT_CTL_HOIST_PRINTF_H_
#define T_OPT_ASSERT_CTL_HOIST_PRINTF_H_

#define T_OPT_ASSERT_CTL_HOIST_PRINTF 1

extern int t_opt_assert_ctl_hoist_printf(const char* formatp, ...);
#define VL_PRINTF t_opt_assert_ctl_hoist_printf

#endif
