// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Hyeonggyu Kim
// SPDX-License-Identifier: CC0-1.0

module t;
  logic a;

  class waiter;
    task wait5();
      #5;
    endtask
  endclass

  waiter w = new;

  // Timing control is only in a called (not inlined) task
  always @* if (a) w.wait5();
endmodule
