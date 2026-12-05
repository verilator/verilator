// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t(output bit [31:0] y);
  bit clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  bit rst_n = 0;
  bit srst = 0;
  bit en = 0;
  bit [31:0] a = 1;
  bit [31:0] s = 0;
  bit [31:0] q = 0;
  bit [31:0] golden_s = 0;
  bit [31:0] golden_q = 0;
  bit [31:0] w;
  bit [31:0] wq;

  initial begin
    #13 rst_n = 1;
  end

  always @(negedge clk) begin
    a <= a * 32'd1664525 + 32'd1013904223;
    en <= ~en;
    cyc <= cyc + 1;
    if (cyc == 37) rst_n <= 0;
    if (cyc == 43) rst_n <= 1;
    if (cyc == 67) srst <= 1;
    if (cyc == 73) srst <= 0;
  end

  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) s <= 0;
    else if (en) begin
      w = (a * 32'd1103515245) ^ (a >> 7);
      s <= w;
    end
  end

  always @(posedge clk) begin
    if (srst) q <= 0;
    else if (en) begin
      wq = (a * 32'd22695477) ^ (a >> 3);
      q <= wq;
    end
  end

  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) golden_s <= 0;
    else if (en) golden_s <= (a * 32'd1103515245) ^ (a >> 7);
  end

  always @(posedge clk) begin
    if (srst) golden_q <= 0;
    else if (en) golden_q <= (a * 32'd22695477) ^ (a >> 3);
  end

  always @(posedge clk) begin
    `checkh(s, golden_s);
    `checkh(q, golden_q);
    if (cyc == 200) begin
      $write("RESULT %h\n", s ^ q);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  assign y = s ^ q;
endmodule
