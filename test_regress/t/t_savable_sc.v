// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk,
    input in,
    output logic out
);
  sub s(.clk(clk), .in(in), .out(out));

  initial begin
    $display("*-* All Finished *-*\n");
    $finish;
  end
endmodule

module sub (
    input clk,
    input in,
    output logic out
);
  /*verilator no_inline_module*/
  always @(posedge clk) out <= in;
endmodule
