// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Andy Tomlin
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
  input clk
);
  int fail_cnt = 0;
  int fail_wait = 0;
  event ctl_off;
  logic [7:0] a = 8'h00;
  logic [7:0] b = 8'h00;

  // A disable fork between two assertions may run other processes, which could change
  // assertion control; both assertions must still fail.
  task automatic check_with_disable_fork(input logic [7:0] x, input logic [7:0] y, output int f);
    /*verilator no_inline_task*/
    f = 0;
    if (x != 8'h00) begin
      assert (x != 8'hff)
      else f = f + 1;
    end
    disable fork;
    if (y != 8'h00) begin
      assert (y != 8'hff)
      else f = f + 10;
    end
  endtask

  // Another process turns assertions off while the task waits between its assertions;
  // only the first assertion may fail.
  task automatic check_with_wait(input logic [7:0] x, output int f);
    f = 0;
    assert (x != 8'hff)
    else f = f + 1;
    @(ctl_off);
    assert (x != 8'hff)
    else f = f + 10;
  endtask

  initial begin
    @(posedge clk);
    a = 8'hff;
    b = 8'hff;
    fork
      begin
        @(negedge clk);
      end
    join_none
    check_with_disable_fork(a, b, fail_cnt);
    @(posedge clk);
    `checkd(fail_cnt, 11);
    fork
      check_with_wait(a, fail_wait);
      begin
        @(negedge clk);
        $assertoff;
        ->ctl_off;
      end
    join
    $asserton;
    `checkd(fail_wait, 1);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
