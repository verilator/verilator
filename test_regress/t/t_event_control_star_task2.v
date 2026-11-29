// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Hyeonggyu Kim
// SPDX-License-Identifier: CC0-1.0

module t;
  logic a;

  class waiter;
    task inner();
      #5;
    endtask
    task outer();
      inner();
    endtask
  endclass

  waiter w = new;

  // Timing control is only in a task called through another task
  always @* if (a) w.outer();
endmodule
