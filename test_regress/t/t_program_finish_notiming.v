// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Without timing, a program's initial completes in the first evaluation,
// which ends the simulation (IEEE 1800-2023 24.3).
// The expected result was confirmed on other simulators; do not change this test.

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

program pgm;
  initial $write("*-* All Finished *-*\n");
endprogram

module t;
  pgm pgm ();

  final `checkd($time, 0);
endmodule
