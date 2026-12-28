// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2003 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  reg [43:0] mi;
  reg sel;
  reg [3:0] sel2;
  localparam logic signed [2:0] NEG = -1;

  always @(posedge clk) begin
    mi = 44'h123;
    sel = mi[44];
    sel2 = mi[44:41];
    sel = mi[NEG];
    $write("Bad select %x %x\n", sel, sel2);
  end
endmodule
