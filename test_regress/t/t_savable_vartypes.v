// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk,
    input [63:0] in,
    input [1:0] n
);
  typedef struct packed {
    logic [63:0] a;
    logic [63:0] b;
  } S;

  S s;
  int a[4];
  int cyc = 0;

  always @(posedge clk) begin
    for (int i = 0; i < n; i++) a[i] <= a[i] + 1;
    s <= {in, in};
    cyc <= cyc + 1;
    if (cyc == 2) begin
      $display("%0d %0d", a[0], s);
      $finish;
    end
  end
endmodule
