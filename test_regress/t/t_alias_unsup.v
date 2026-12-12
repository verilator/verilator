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
endmodule
