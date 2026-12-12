// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Alexander Papadopoulos
// SPDX-License-Identifier: CC0-1.0

module t;
  logic [31:0] mem[32'h8000_0000 : 32'h8000_0000 + 2**16];  // <--- Warning
  logic [32'h8000_0001 : 32'h8000_0000] packed_bad;  // <--- Warning
  logic [7:0] wide_bad[40'h8000_0000 : 40'h8000_0003];  // <--- Warning
  sub #(.BASE(32'h8000_0000)) u_sub ();
  logic [7:0] neg_ok[-4 : -1];
  logic [32'sh8000_0001 : 32'sh8000_0000] signed_neg_ok;
  logic [7:0] max_ok[32'h7fff_fffe : 32'h7fff_ffff];
  sub u_sub_ok ();
endmodule

module sub #(
    parameter BASE = 0
);
  logic [7:0] param_bad[BASE : BASE + 3];  // <--- Warning
endmodule
