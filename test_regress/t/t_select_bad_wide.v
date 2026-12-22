// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input wire [7:0] in,
    output wire [7:0] y,
    output wire x
);
  assign y[48'h746573742e76] = 1'b1;
  assign y["abcdef"] = 1'b1;
  assign y[48'h1_0000_0000] = 1'b1;
  assign x = in[48'h746573742e76];

  wire [48'h1_0000_0000:48'h1_0000_0007] w;
  assign w = 8'd0;
endmodule
