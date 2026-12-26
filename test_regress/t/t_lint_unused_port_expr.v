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
  assign y = a;
endmodule
