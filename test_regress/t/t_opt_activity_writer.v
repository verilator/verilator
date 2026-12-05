// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t(output int y, output int o);
  bit clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;

  bit [1:0] sel;
  int a;
  int b;
  always @(negedge clk) begin
    sel <= cyc[1:0];
    a <= cyc * 3 + 1;
    b <= cyc * 5 + 2;
  end

  int helper;
  int x;
  int v;
  bit gclk;
  int r;

  always_comb helper = a + b;

  always @(posedge clk) begin
    x = v;
    v = x + cyc;
    gclk = x[0] ^ helper[0] ^ sel[0];
  end

  always @(posedge gclk) r <= v;
  assign y = v ^ helper;
  assign o = r;

  int sum = 0;
  int checks = 0;
  always @(posedge clk) begin
    if ($isunknown(y) || $isunknown(o)) begin
      $write("%%Error: unknown output at cycle %0d\n", cyc);
      $stop;
    end
    sum <= sum + y + o;
    checks <= checks + 1;
    if (checks == 400) begin
      $write("*-* All Finished *-*\n");
      $write("SUM %0d\n", sum);
      $finish;
    end
  end
endmodule
