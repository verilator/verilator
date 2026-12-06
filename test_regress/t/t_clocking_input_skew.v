// DESCRIPTION: Verilator: Clocking input skews with different time units and precision
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

`timescale 1ns / 1ps

module t;
  bit clk;
  logic [7:0] data_sub;
  logic [7:0] data_int;
  bit rounded_zero;

  clocking cb @(posedge clk);
    input #400ps data_sub;
    input #2ns data_int;
    input #0.0004 rounded_zero;
  endclocking

  always @(posedge clk) rounded_zero <= ~rounded_zero;

  initial begin
    for (int i = 0; i < 2; ++i) begin
      clk = 0;
      data_sub = 8'h11 + 8'(i);
      data_int = 8'h33 + 8'(i);

      // The 2ns and 400ps samples precede the updates at 8.4ns and 9.8ns.
      #8.4 data_int = 8'h44;
      #1.4 data_sub = 8'h22;
      #0.2 clk = 1;
      #0.1;

      `checkh(cb.data_sub, 8'h11 + 8'(i))
      `checkh(cb.data_int, 8'h33 + 8'(i))
      // A skew that rounds to zero samples in Observed, after the NBA update.
      `checkh(cb.rounded_zero, ~i[0])
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
