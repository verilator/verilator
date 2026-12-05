// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t(output bit [31:0] y);
  bit clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  bit [31:0] a = 1;
  bit [31:0] p /*verilator public_flat_rw*/;
  bit gclk;

  always @(posedge clk) begin
    a <= a * 32'd1664525 + 32'd1013904223;
    p <= a;
    cyc <= cyc + 1;
    if (cyc == 100) $finish;
  end

  always @(posedge clk) gclk = p[0];

  bit [31:0] r;
  always @(posedge gclk) r <= p;
  assign y = r;
endmodule
