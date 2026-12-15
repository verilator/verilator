// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Killed program threads, or ones disabled by disable fork, must not hold off
// the end of simulation whatever they were waiting on.
// The expected result was confirmed on other simulators; do not change this test.

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

package pkg;
  bit ran_selfkill;
  bit ran_delayer;
  bit ran_waiter;
  bit ran_child;
  bit ran_disabled;
endpackage

program pgm;
  process delayer;
  process waiter;
  process child;
  event never;

  initial begin
    process::self().kill();
    #500;
    pkg::ran_selfkill <= 1;
  end

  initial begin
    delayer = process::self();
    #500;
    pkg::ran_delayer <= 1;
  end

  initial begin
    waiter = process::self();
    @never;
    pkg::ran_waiter <= 1;
  end

  initial begin
    fork
      begin
        child = process::self();
        #500;
        pkg::ran_child <= 1;
      end
    join_none
    #10;
    delayer.kill();
    waiter.kill();
    child.kill();
    fork
      begin
        #500;
        pkg::ran_disabled <= 1;
      end
    join_none
    #10;
    disable fork;
  end
endprogram

module clkgen;
  logic clk = 0;
  always #10 clk = ~clk;

  // Safety net so a run that never finishes errors instead of hanging
  initial begin
    #1000;
    $write("%%Error: %s:%0d: Simulation continued after program completed\n", `__FILE__,
           `__LINE__);
    `stop;
  end
endmodule

module t;
  clkgen clkgen ();
  pgm pgm ();

  final begin
    `checkd(pkg::ran_selfkill, 0);
    `checkd(pkg::ran_delayer, 0);
    `checkd(pkg::ran_waiter, 0);
    `checkd(pkg::ran_child, 0);
    `checkd(pkg::ran_disabled, 0);
    `checkd($time, 20);
  end
endmodule
