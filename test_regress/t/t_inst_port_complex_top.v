// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
  input .a(x),
  output .y(yo),
  inout .p(w)
);
  logic [3:0] x;
  logic [3:0] yo;
  wire [3:0] w;
  logic [3:0] a;
  assign a = x ^ 4'h5;
  assign w = x ^ 4'h3;
  assign yo = a;
endmodule
