// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Without timing, a program's initial completes in the first evaluation,
// which ends the simulation (IEEE 1800-2023 24.7).

program pgm;
  initial $write("*-* All Finished *-*\n");
endprogram

module t;
  pgm pgm ();
endmodule
