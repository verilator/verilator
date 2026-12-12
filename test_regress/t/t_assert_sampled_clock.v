// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// Explicit clocking event argument of sampled value functions (IEEE 1800-2023 16.9.3)
module t;
  logic clk = 0;
  logic a = 0;
  int k = 0;  // Index of the current posedge of clk

  always #5 clk = ~clk;  // posedge at 5, 15, 25, ...; negedge at 10, 20, 30, ...

  // A[i] is 'a' sampled at edge i (even i: posedge i/2, odd i: negedge), set 2 after edge i-1
  localparam bit [12:0] A = 13'b1_1001_0011_0110;
  initial begin
    #2;
    for (int i = 1; i <= 12; ++i) #5 a = A[i];
  end

  // Expected value at posedge k. With '_P' the previous value is from the previous posedge,
  // with '_N' from the previous negedge, which is also the previous change of clk.
  localparam bit [6:0] ROSE_P = 7'b1010010;
  localparam bit [6:0] FELL_P = 7'b0101000;
  localparam bit [6:0] STABLE_P = 7'b0000101;
  localparam bit [6:0] CHANGED_P = 7'b1111010;
  localparam bit [6:0] ROSE_N = 7'b0010100;
  localparam bit [6:0] FELL_N = 7'b0001000;
  localparam bit [6:0] STABLE_N = 7'b1100011;
  localparam bit [6:0] CHANGED_N = 7'b0011100;
  localparam bit [6:0] PAST_P = 7'b0101100;
  localparam bit [6:0] PAST_N = 7'b1001010;

  always @(posedge clk) begin
    `checkh($rose(a, @(posedge clk)), ROSE_P[k]);
    `checkh($fell(a, @(posedge clk)), FELL_P[k]);
    `checkh($stable(a, @(posedge clk)), STABLE_P[k]);
    `checkh($changed(a, ), CHANGED_P[k]);
    `checkh($rose(a, @(negedge clk)), ROSE_N[k]);
    `checkh($fell(a, @clk), FELL_N[k]);
    `checkh($stable(a, @(negedge clk)), STABLE_N[k]);
    `checkh($changed(a, @clk), CHANGED_N[k]);
    `checkh($past(a, 1, , @(posedge clk)), PAST_P[k]);
    `checkh($past(a, 1, , @(negedge clk)), PAST_N[k]);
    k <= k + 1;
  end

  assert property (@(posedge clk) $rose(a, @(negedge clk)) == ROSE_N[k]);
  assert property (@(posedge clk) $fell(a, @(posedge clk)) == FELL_P[k]);
  assert property (@(posedge clk) $stable(a, @clk) == STABLE_N[k]);
  assert property (@(posedge clk) $changed(a, ) == CHANGED_P[k]);
  assert property (@(posedge clk) $past(a, 1, , @(negedge clk)) == PAST_N[k]);
  assert property (@(posedge clk) $rose(a, @(negedge clk)) |=> $past(a, 1, , @(posedge clk)));

  initial begin
    #68;
    `checkh(k, 7);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
