// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Aditya Shevade
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Cls;
  static rand bit [6:0] s;
  rand bit [6:0] x;
  rand bit [6:0] y;
endclass

module t;
  Cls c = new;

  task automatic wait_randomize();
    wait (c.randomize(s) != 0);
  endtask

  // A randomize() with arguments in a wait condition is evaluated, and restores rand_mode after
  initial begin
    automatic int n = 0;
    wait (c.randomize(x) != 0);
    `checkd(c.y.rand_mode(), 1);
    wait (n == 0 && c.randomize(y) != 0) n = 1;
    `checkd(n, 1);
    `checkd(c.x.rand_mode(), 1);
    wait_randomize();
    `checkd(c.s.rand_mode(), 1);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
