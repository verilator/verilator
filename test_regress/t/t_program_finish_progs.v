// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// The simulation ends once all initial procedures of all programs have ended,
// whether or not threads they forked are still running (IEEE 1800-2023 24.3).
// The expected result was confirmed on other simulators; do not change this test.

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

package pkg;
  int a_ticks = 0;
  int b_ticks = 0;
endpackage

// The initial ends at 50, but the simulation continues as another program is running.
// The child that never ends does not hold off the end of the simulation.
program pa;
  initial begin
    fork
      forever begin
        #10;
        pkg::a_ticks <= pkg::a_ticks + 1;
      end
    join_none
    #50;
  end
endprogram

program pb;
  // Ends at 120, but the child keeps running as the second initial is still running
  initial begin
    fork
      forever begin
        #10;
        pkg::b_ticks <= pkg::b_ticks + 1;
      end
    join_none
    #120;
  end
  // The last initial of all programs, the simulation ends at 200 when it does
  initial begin
    #200;
    `checkd(pkg::b_ticks > 15, 1);
  end
endprogram

module t;
  pa pa ();
  pb pb ();

  final `checkd($time, 200);

  // Safety net so a run that never finishes errors instead of hanging
  initial begin
    #1000;
    $write("%%Error: %s:%0d: Simulation continued after programs completed\n", `__FILE__,
           `__LINE__);
    `stop;
  end
endmodule
