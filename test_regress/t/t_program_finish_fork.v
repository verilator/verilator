// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// The simulation must wait for threads forked by a program initial, including
// from tasks it calls and after fork..join_any and fork..join, which outlive
// the initial itself (IEEE 1800-2023 24.7).

`define stop $stop

program pgm;
  task automatic spawn();
    fork
      begin
        #200;
        $write("task child done\n");
      end
    join_none
  endtask

  initial begin
    fork
      begin
        #100;
        $write("child done\n");
      end
    join_none
    spawn();
    fork
      #30 $write("join_any a\n");
      #60 $write("join_any b\n");
    join_any
    fork
      #5 $write("join a\n");
      #15 $write("join b\n");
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
endmodule
