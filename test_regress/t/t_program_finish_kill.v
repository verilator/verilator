// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Killed program threads, or ones disabled by disable fork, must not hold off
// the end of simulation whatever they were waiting on.

`define stop $stop

program pgm;
  process delayer;
  process waiter;
  process child;
  event never;

  initial begin
    process::self().kill();
    #500;
    $write("selfkill ran\n");
  end

  initial begin
    delayer = process::self();
    #500;
    $write("delayer ran\n");
  end

  initial begin
    waiter = process::self();
    @never;
    $write("waiter ran\n");
  end

  initial begin
    fork
      begin
        child = process::self();
        #500;
        $write("child ran\n");
      end
    join_none
    #10;
    delayer.kill();
    waiter.kill();
    child.kill();
    fork
      begin
        #500;
        $write("disabled ran\n");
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
endmodule
