// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module sub (
    input a,
    input b
);
endmodule

module t;
  parameter P = 'h1_0000_0000;
  parameter Q = 5;
  logic [31:0] x;
  logic y;

  sub s (
      .a(),
      .b(y)
  );

  initial begin
    $display("%d", P);
    x = {<<{Q}};
    x = {>>{'h5}};
  end
endmodule
