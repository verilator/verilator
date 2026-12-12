// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module sub_dump (
  input var logic [3:0] .pi(xi),
  output logic [3:0] .po(xo),
  inout wire [1:0] .pio(wio),
  ref int .pr(rv)
);
  logic [3:0] xi;
  logic [3:0] xo;
  wire [1:0] wio;
  int rv;
  assign xo = xi;
endmodule

module nansi_dump (
  a[1:0],
  .b(b)
);
  input [1:0] a;
  output [1:0] b;
  assign b = a;
endmodule

module t (
  input logic [3:0] din,
  output logic [3:0] dout,
  inout wire [1:0] dio
);
  int rval;
  sub_dump u1 (
    .pi(din),
    .po(dout),
    .pio(dio),
    .pr(rval)
  );
  wire [1:0] nb;
  nansi_dump u2 (
    din[1:0],
    nb
  );
endmodule
