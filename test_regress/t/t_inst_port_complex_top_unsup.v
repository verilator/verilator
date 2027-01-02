// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
  .a(x),
  .y(yo),
  {c, d}
);
  input [3:0] x;
  output [3:0] yo;
  input [1:0] c;
  input [1:0] d;
  assign yo = x ^ {c, d};
endmodule
