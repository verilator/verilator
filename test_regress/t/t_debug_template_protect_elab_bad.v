// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2027 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module sub #(
    parameter int W = 4
) (
    output logic [W-1:0] o
);
  if (W > 2) begin : gen_hi
    assign o = '1;
  end else begin : gen_lo
    assign o = '0;
  end
endmodule

module t;
  logic [3:0] d4;
  logic [7:0] d8;
  sub #(4) u_def (.o(d4));
  sub #(8) u_ovr (.o(d8));
endmodule
