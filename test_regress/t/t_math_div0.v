// DESCRIPTION: Verilator: Verilog Test module
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2020 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (  /*AUTOARG*/
    // Inputs
    clk,
    // Outputs
    y,
    d2,
    m2,
    d3,
    m3
);
  input clk;
  output [3:0] y;
  output [31:0] d2;
  output [31:0] m2;
  output [63:0] d3;
  output [63:0] m3;
  // bug775
  // verilator lint_off WIDTH
  assign y = ((0 / 0) ? 1 : 2) % 0;

  // bug2460
  reg [31:0] b = 0;
  assign d2 = $signed(32'h80000000) / $signed(b);
  assign m2 = $signed(32'h80000000) % $signed(b);
  reg [63:0] b3 = 0;
  assign d3 = $signed(64'h80000000_00000000) / $signed(b3);
  assign m3 = $signed(64'h80000000_00000000) % $signed(b3);

  always @(posedge clk) begin
    b <= b - 1;
    b3 <= b3 - 1;
    if (b == '1) begin
      if (d2 !== 32'h80000000 || m2 !== 0) $fatal(1, "32-bit division: q=%h r=%h", d2, m2);
      if (d3 !== 64'h80000000_00000000 || m3 !== 0) $fatal(1, "64-bit division: q=%h r=%h", d3, m3);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
