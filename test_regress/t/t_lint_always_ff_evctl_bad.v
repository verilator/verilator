// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input logic clk,
    input logic d
);
  logic q1;
  logic q2;

  // No event control
  always_ff q1 <= d;

  // Event control not leading
  always_ff begin
    q2 <= d;
    @(posedge clk);
  end

endmodule
