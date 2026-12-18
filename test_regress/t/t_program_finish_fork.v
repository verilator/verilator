// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// The simulation ends when the program initial ends, at 55, without waiting for
// threads it forked, including from tasks it calls and after fork..join_any
// (IEEE 1800-2023 24.3).
// The expected result was confirmed on other simulators; do not change this test.

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

package pkg;
  bit ran_task_child;
  bit ran_child;
  bit ran_join_any_a;
  bit ran_join_any_b;
  bit ran_join_a;
  bit ran_join_b;
endpackage

program pgm;
  task automatic spawn();
    fork
      begin
        #200;
        pkg::ran_task_child <= 1;
      end
    join_none
  endtask

  initial begin
    fork
      begin
        #100;
        pkg::ran_child <= 1;
      end
    join_none
    spawn();
    fork
      #30 pkg::ran_join_any_a <= 1;
      #60 pkg::ran_join_any_b <= 1;
    join_any
    fork
      #5 pkg::ran_join_a <= 1;
      #15 pkg::ran_join_b <= 1;
    join
    #10;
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
    `checkd(pkg::ran_join_any_a, 1);
    `checkd(pkg::ran_join_a, 1);
    `checkd(pkg::ran_join_b, 1);
    `checkd(pkg::ran_join_any_b, 0);
    `checkd(pkg::ran_child, 0);
    `checkd(pkg::ran_task_child, 0);
    `checkd($time, 55);
  end
endmodule
