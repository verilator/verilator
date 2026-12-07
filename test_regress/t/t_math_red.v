// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2004 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t (
    input clk
);

  integer cyc;
  initial cyc = 0;

  reg [67:0] r;

  wire and_reduce = &r;
  wire or_reduce = |r;
  wire xor_reduce = ^r;
  wire xnor_reduce = ~^r;
  wire check_equal = r == 68'hffff_ffff_ffff_ffff_f;

  always @(posedge clk) begin
`ifdef TEST_VERBOSE
    $display("cyc=%0d, r = %x, and_reduce = %x, or=%x xor=%x check_equal = %x", cyc, r, and_reduce,
             or_reduce, xor_reduce, check_equal);
`endif
    cyc <= cyc + 1;
    if (cyc == 1) begin
      r <= 68'd0;
    end
    else if (cyc == 10) begin
      `checkh(r, 68'h0000_0000_0000_0000_0);
      `checkh(and_reduce, '0);
      `checkh(or_reduce, '0);
      `checkh(xor_reduce, '0);
      `checkh(xnor_reduce, '1);
      r <= 68'hffff_ffff_ffff_ffff_e;
    end
    else if (cyc == 11) begin
      `checkh(r, 68'hffff_ffff_ffff_ffff_e);
      `checkh(and_reduce, '0);
      `checkh(or_reduce, '1);
      `checkh(xor_reduce, '1);
      `checkh(xnor_reduce, '0);
      r <= 68'hffff_ffff_ffff_ffff_f;
    end
    else if (cyc == 12) begin
      `checkh(r, 68'hffff_ffff_ffff_ffff_f);
      `checkh(and_reduce, '1);
      `checkh(or_reduce, '1);
      `checkh(xor_reduce, '0);
      `checkh(xnor_reduce, '1);
    end
    else if (cyc == 90) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
    else begin
      r <= 68'd0;
    end
  end

  // Reductions over a 1-bit flop combined with a wide constant
  logic red1_a;
  logic red1_d;
  logic red1_xor;
  logic red1_xnor;
  logic red1_and;
  logic red1_and0;
  logic red1_nand;
  logic red1_or;
  logic red1_or1;
  logic red1_nor;
  always_ff @(posedge clk) begin
    red1_a <= cyc[0];
    red1_d <= red1_a;
    red1_xor <= ^(96'(red1_a) | 96'h8000_0000_0000_0000_0000_0000);
    red1_xnor <= ~^(96'(red1_a) | 96'h8000_0000_0000_0000_0000_0000);
    red1_and <= &(96'(red1_a) | 96'hffff_ffff_ffff_ffff_ffff_fffe);
    red1_and0 <= &(96'(red1_a) | 96'h8000_0000_0000_0000_0000_0000);
    red1_nand <= ~&(96'(red1_a) | 96'hffff_ffff_ffff_ffff_ffff_fffe);
    red1_or <= |(96'(red1_a) & 96'h8000_0000_0000_0000_0000_0001);
    red1_or1 <= |(96'(red1_a) | 96'h8000_0000_0000_0000_0000_0000);
    red1_nor <= ~|(96'(red1_a) & 96'h8000_0000_0000_0000_0000_0001);
    if (cyc > 3) begin
      `checkh(red1_xor, ~red1_d);
      `checkh(red1_xnor, red1_d);
      `checkh(red1_and, red1_d);
      `checkh(red1_and0, 1'b0);
      `checkh(red1_nand, ~red1_d);
      `checkh(red1_or, red1_d);
      `checkh(red1_or1, 1'b1);
      `checkh(red1_nor, ~red1_d);
    end
  end
endmodule
