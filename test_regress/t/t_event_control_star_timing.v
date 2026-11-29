// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Hyeonggyu Kim
// SPDX-License-Identifier: CC0-1.0

module t;
  logic en;
  logic q;
  always @* if (en) q <= #5 ~q;
endmodule
