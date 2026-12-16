// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// The initial ends at 100, which ends the simulation although the thread it
// forked never ends (IEEE 1800-2023 24.3).
// The expected result was confirmed on other simulators; do not change this test.

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

program p;
  logic clk;
  initial begin
    fork
      forever #5 clk = ~clk;
    join_none
    #100;
    $display("Ending now");
  end
endprogram

module t;
  p p ();

  final `checkd($time, 100);

  // Safety net so a run that never finishes errors instead of hanging
  initial begin
    #1000;
    $write("%%Error: %s:%0d: Simulation continued after program completed\n", `__FILE__,
           `__LINE__);
    `stop;
  end
endmodule
