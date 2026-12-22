// DESCRIPTION: Verilator: Verilog Test module for unsupported 'alias' operand
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input wire [3:0] a,
    input wire b,
    input int i
);
  // verilator lint_off ASSIGNIN
  alias a[i] = b;
  // verilator lint_on ASSIGNIN

  wire [7:0] ua[2];
  wire [7:0] ub[2];
  sub_unpacked u_unpacked (
      .a(ua),
      .b(ub)
  );
endmodule

module sub_unpacked (
    inout wire [7:0] a[2],
    inout wire [7:0] b[2]
);
  alias a = b;
endmodule
