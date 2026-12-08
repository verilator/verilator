// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  int q[$];
  int sum_cnt = 0;
  bit wait_done = 1'b0;

  always @(q.sum() with (item)) sum_cnt <= sum_cnt + 1;

  initial begin
    fork
      begin
        wait (q.or() with (item == 2));
        wait_done = 1'b1;
      end
    join_none

    #1;
    `checkd(sum_cnt, 0);
    `checkd(wait_done, 1'b0);

    q.push_back(1);
    #1;
    `checkd(sum_cnt, 1);
    `checkd(wait_done, 1'b0);

    q.push_back(2);
    #1;
    `checkd(sum_cnt, 2);
    `checkd(wait_done, 1'b1);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
