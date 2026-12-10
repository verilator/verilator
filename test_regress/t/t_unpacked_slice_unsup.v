// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  byte mem[8] = '{1, 2, 3, 4, 5, 6, 7, 8};
  byte dst[2];
  int idx = 2;

  initial begin
    $display("%p", mem[idx+:2]);
    $display("%p", mem[idx-:2]);
    dst = mem[idx+:2];
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
