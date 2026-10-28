// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// The clocked blocks fire events in parallel with --threads. The clock process fires the same
// events first in each time step, so the clocked blocks fire events already triggered.

class Source;
  event ev;
  task observe();
    forever @ev;
  endtask
endclass

module t;
  bit clk;
  Source a = new;
  Source b = new;

  always @(posedge clk) ->a.ev;
  always @(posedge clk) ->b.ev;

  initial a.observe();
  initial b.observe();

  initial begin
    repeat (200) begin
      #1 clk = ~clk;
      ->a.ev;
      ->b.ev;
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
