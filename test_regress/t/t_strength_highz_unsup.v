// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input a,
    input b
);
  wire array_h0[1:0];
  assign (highz0, strong1) array_h0 = '{a, b};

  wire array_h1[1:0];
  assign (strong0, highz1) array_h1 = array_h0;

  wire (highz0, strong1) array_decl[1:0] = '{a, b};

  wire array_gate[1:0];
  buf (highz0, strong1) gates[1:0] (array_gate, {a, b});

  wire array_delay[1:0];
  assign (highz0, strong1) #(1, 2) array_delay = '{a, b};

  wire #1 net_delay;
  assign (highz0, strong1) net_delay = a;

  wire rise_fall;
  assign (highz0, strong1) #(1, 2) rise_fall = a;

  wire (strong0, highz1) #(1, 2) rise_fall_decl = a;

  wire rise_fall_gate;
  buf (strong0, highz1) #(1, 2) gate (rise_fall_gate, a);
endmodule
