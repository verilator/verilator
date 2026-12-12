// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Compiled with --top-module t.  The recursion has no terminating condition,
// so it must be reported rather than silently dropped.

module t (
    input logic i,
    output logic o
);
  logic mid;
  t u_child (
      .i(i),
      .o(mid)
  );
  assign o = mid ^ i;
endmodule
