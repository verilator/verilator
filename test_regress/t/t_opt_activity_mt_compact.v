// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  bit clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  bit [31:0] a = 32'h12345678;
  bit [31:0] b = 32'h9abcdef0;
  bit [31:0] s = 0;
  bit [31:0] q = 0;
  bit [31:0] chk = 0;

  always @(negedge clk) begin
    cyc <= cyc + 1;
    if ((cyc % 3) == 0) a <= a * 32'd1664525 + 32'd1013904223;
    if ((cyc % 7) == 0) b <= (b ^ (b >> 13)) * 32'd1103515245;
  end

  always @(posedge clk) begin
    bit [31:0] w;
    w = (a * 32'd1103515245) ^ (a >> 7);
    s <= w + b;
    q <= q ^ w;
    chk <= chk ^ s;
  end

  always @(posedge clk) begin
    if (cyc == 200) begin
      $write("RESULT %h\n", chk ^ s ^ q);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
