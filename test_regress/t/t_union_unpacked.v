// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;

  union {
    bit [7:0] val1;
    bit [3:0] val2;
    bit [94:0] wide;
    real r;
  } u;

  initial begin
    u.val1 = 8'h7c;
    if (u.val1 != 8'h7c) $stop;
    if (u.val2 != 4'hc) $stop;
    u.wide = 95'h1234_5678_9abc_def0_1357_2468;
    `checkh(u.wide, 95'h1234_5678_9abc_def0_1357_2468);
    u.r = 1.24;
    if (u.r != 1.24) $stop;
    $display("%p", u);
    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
