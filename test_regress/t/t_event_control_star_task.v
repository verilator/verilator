// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Hyeonggyu Kim
// SPDX-License-Identifier: CC0-1.0

module t;
  int a;
  int runs;

  class waiter;
    task wait5();
      #5;
      ++runs;
    endtask
  endclass

  waiter w = new;

  // Timing control is only in a called (not inlined) task
  always @* if (a >= 0) w.wait5();

  initial begin
    #1 a = 1;
    #20;
    if (runs == 0) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
