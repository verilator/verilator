// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// A program thread that never ends keeps the simulation running (IEEE 1800-2023 24.3),
// until the module finishes it.
// The expected result was confirmed on other simulators; do not change this test.

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

program forever_pgm;
  initial wait (0);
endprogram

module t;
  forever_pgm forever_pgm ();

  final `checkd($time, 100);

  initial begin
    #100;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
