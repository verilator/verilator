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

  bit sel;
  int a;
  int b;
  always @(negedge clk) begin
    sel <= cyc[0];
    a <= cyc * 3 + 1;
    b <= cyc * 7 + 2;
  end

  int acc;
  bit gclk;
  int r;

  always @(posedge clk) begin
    if (sel) begin
      $write("");
      acc = a + cyc;
      y = b;
    end else begin
      $write("");
      acc = b - cyc;
      y = a;
    end
    gclk = acc[0];
  end

  always @(posedge gclk) r <= acc;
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
