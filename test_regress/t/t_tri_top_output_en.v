// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Guillem Cabo
// SPDX-License-Identifier: CC0-1.0

// With --pins-inout-enables, a top-level output that can be Z gets an __en output

module t_sub (
    output o,
    input en,
    input d
);
  assign o = en ? d : 1'bz;
endmodule

module t (
    output od,  // open drain
    output [6:0] bus,
    output sub_o,  // Z from a submodule
    output plain,  // never Z: no __en
    input c,
    input [1:0] en,
    input [6:0] d
);
  assign od = c ? 1'b0 : 1'bz;
  assign bus[2:0] = en[0] ? d[2:0] : 3'bz;
  assign bus[6:3] = en[1] ? d[6:3] : 4'bz;
  assign plain = d[0];
  t_sub sub (
      .o(sub_o),
      .en(en[0]),
      .d(d[0])
  );
endmodule
