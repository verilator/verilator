// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;

  union {
    bit [7:0] val1;
    bit [3:0] val2;
    bit [95:0] wide;
    real r;
  } u;

  initial begin
    u.val1 = 8'h7c;
    if (u.val1 != 8'h7c) $stop;
    if (u.val2 != 4'hc) $stop;
    u.wide = 96'h1234_5678_9abc_def0_1357_2468;
    if (u.wide != 96'h1234_5678_9abc_def0_1357_2468) $stop;
    u.r = 1.24;
    if (u.r != 1.24) $stop;
    $display("%p", u);
    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
