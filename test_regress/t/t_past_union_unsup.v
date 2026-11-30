// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Martin Velay
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  typedef union {
    bit [1:0] a;
    bit b;
  } u_t;
  u_t u;

  function automatic bit [1:0] f(u_t v);
    return {1'b1, v.b};
  endfunction

  always @(posedge clk) if ($past(f(u)[0])) $stop;  // Unsup
endmodule
