// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// A program thread that never ends keeps the simulation running (IEEE 1800-2023 24.7),
// until the module finishes it.

program forever_pgm;
  initial wait (0);
endprogram

module t;
  forever_pgm forever_pgm ();

  initial begin
    #100;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
