// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// A program's initial block completes and prints "All Finished", but a
// free-running clock in a module still has events scheduled. Simulation must
// end when the program completes, unlike modules (IEEE 1800-2023 24.7).

`define stop $stop

program pgm;
  initial begin
    #50;
    $write("*-* All Finished *-*\n");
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
endmodule
