// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  logic clk = 1'b0;

  // Parent waiting in fork..join when a branch ends the simulation
  initial begin
    fork
      forever #5 clk = ~clk;
      begin
        #100;
        $write("*-* All Finished *-*\n");
        $finish;
      end
    join
  end
endmodule
