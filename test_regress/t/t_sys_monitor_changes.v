// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2020 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module sub;
  logic [6:0] val = 7'd20;
  event ev;
endmodule

module t;

  bit clk;
  int a, b;
  event e;
  sub u_sub ();

  always #10 clk = ~clk;

  initial begin
    $monitor("[%0t] a=%0d b=%0d", $time, a, b);
    #1;  // So not on clock edge
    #100;
    a = 10;
    #10;
    b = 20;
    #10;
    a = 11;
    #10;
    b = 22;
    #10;
    // Changes in both the active and NBA regions, displays once with the final values
    a = 12;
    a <= 13;
    #10;
    $monitoroff;
    #10;
    // Displays immediately, without a value change
    $monitoron;
    #10;
    // Displays when invoked, without a value change
    $monitor("[%0t] second b=%0d", $time, b);
    #10;
    // Nothing to monitor, displays only when invoked
    $monitor("[%0t] no args", $time);
    #10;
    $monitoroff;
    #10;
    // Displays immediately, also with nothing to monitor
    $monitoron;
    #100;
    #10;
    // Displays when a hierarchical reference changes
    $monitor("[%0t] u_sub.val=%0d b=%0d", $time, u_sub.val, b);
    #10;
    u_sub.val = 7'd99;
    #10;
    u_sub.val = 7'd99;
    #10;
    b = 23;
    #10;
    u_sub.val = 7'd3;
    #10;
    // Displays when a hierarchical event argument is triggered
    $monitor("[%0t] u_sub.ev.triggered=%0d", $time, u_sub.ev.triggered);
    #10;
    ->u_sub.ev;
    #10;
    // Displays when an event argument is triggered
    $monitor("[%0t] e.triggered=%0d", $time, e.triggered);
    #10;
    ->e;
    #1;
    // Off by the end of the time step in which e.triggered falls back to 0
    $monitoroff;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
