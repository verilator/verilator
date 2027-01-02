// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module unnamed_miss (
  a[0],
  a[1]
);
  input [1:0] a;
endmodule

// Check UNUSEDSIGNAL reports user-visible names, not internal proxy names.
module t (
  input .p(a),
  input .q(b),
  input .e(),
  output logic [3:0] y
);
  logic [3:0] a;
  logic [3:0] b;
  logic [3:0] p;
  unnamed_miss u_um (a[0]);
  logic [3:0] rv = 4'h1;
  wire [3:0] ro;
  ref_ro u_rro (.rp(rv), .o(ro));
  assign y = a ^ ro;
endmodule

module ref_ro (
  ref .rp(rvar),
  output logic [3:0] o
);
  logic [3:0] rvar;
  assign o = rvar;
endmodule
