// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Verilator Contributors
// SPDX-License-Identifier: CC0-1.0

package pkg;
  typedef logic T;
endpackage

class C;
endclass

module m (
    input wire a
);
endmodule

module mc (
    input C a
);
endmodule

module mo (
    output logic o
);
endmodule

module mp #(
    parameter type P = int
) (
    input wire a
);
endmodule

module t;
  typedef logic T;
  localparam type PT = logic;
  m u (T);
  m v (.a(pkg::T));
  mc w (C);
  m x (PT);
  mp #(T) y (.a(T));
  mo z (T);
endmodule
