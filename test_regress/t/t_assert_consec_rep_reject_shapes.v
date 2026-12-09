// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Madhusudan Kannan
// SPDX-License-Identifier: CC0-1.0

module t (
    input logic clk
);
  logic a, b, c, d;

  // Only 'rep[*N:$] ##0 endpoint' with N > 0, pure boolean operands and an optional chain of
  // single-cycle pure prefixes takes the live-repetition reject path. Each shape below is
  // outside that set and must keep compiling on the general path.
  assert property (@(posedge clk) a [*1:3] ##0 b);  // Bounded repetition
  assert property (@(posedge clk) a [*0:$] ##0 b);  // Zero minimum
  assert property (@(posedge clk) a [*1:$] ##1 b);  // Nonzero delay to the endpoint
  assert property (@(posedge clk) a [*1:$] ##[0:1] b);  // Range delay to the endpoint
  assert property (@(posedge clk) a [*1:$] ##0 (b ##1 c));  // Multi-cycle endpoint
  assert property (@(posedge clk) ##1 (a [*1:$] ##0 b));  // Delay without a prefix
  assert property (@(posedge clk) (a ##1 b) ##1 (c [*1:$] ##0 d));  // Multi-cycle prefix
  /* verilator lint_off SIDEEFFECT */
  assert property (@(posedge clk) (a, $display("m")) [*1:$] ##0 b);  // Impure repetition
  assert property (@(posedge clk) a [*1:$] ##0 (b, $display("m")));  // Impure endpoint
  assert property (@(posedge clk) (a, $display("m")) ##1 (b [*1:$] ##0 c));  // Impure prefix
  /* verilator lint_on SIDEEFFECT */

  // A single-cycle pure prefix keeps the live-repetition path.
  assert property (@(posedge clk) a ##2 (b [*1:$] ##0 c));
endmodule
