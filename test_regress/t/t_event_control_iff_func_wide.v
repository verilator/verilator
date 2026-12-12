// DESCRIPTION: Verilator: Test event control iff calling a function with a wide result
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  logic clk;
  logic q;

  function automatic logic [64:0] fn(input logic [32:0] a);
    logic [64:0] tmp = 65'h1;
    if (tmp[0]) tmp = tmp ^ 65'((a == 33'h0) ? {3'h0, 64'h19056020410428b0, a} : 100'h1);
    return tmp;
  endfunction

  /* verilator lint_off SIDEEFFECT */
  always @(posedge clk iff (|(32'(fn(33'h0))))) begin
    q <= ~q;
  end
  /* verilator lint_on SIDEEFFECT */

  initial begin
    clk = 1'b0;
    q = 1'b0;
    #1 clk = 1'b1;
    #1;
    if (q !== 1'b1) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
