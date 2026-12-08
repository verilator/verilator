// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************

#ifndef TEST_TRACE_H_
#define TEST_TRACE_H_

// clang-format off
#if VM_TRACE
# if VM_SC
#  if VM_TRACE_FST
#   include <verilated_fst_sc.h>
#  endif
#  if VM_TRACE_SAIF
#   include <verilated_saif_sc.h>
#  endif
#  if VM_TRACE_VCD
#   include <verilated_vcd_sc.h>
#  endif
# else
#  if VM_TRACE_FST
#   include <verilated_fst_c.h>
#  endif
#  if VM_TRACE_SAIF
#   include <verilated_saif_c.h>
#  endif
#  if VM_TRACE_VCD
#   include <verilated_vcd_c.h>
#  endif
# endif
#endif
// clang-format on

#endif  // Guard
