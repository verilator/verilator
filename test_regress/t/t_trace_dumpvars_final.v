// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define STRINGIFY(x) `"x`"
// verilog_format: on

module t;
  timeunit 1ps; timeprecision 1ps;

  int cyc = 3;

  initial begin
    $write("*-* All Finished *-*\n");
    $finish;
  end

  // No values follow, but the file still declares the signals
  final begin
    $dumpfile({`STRINGIFY(`TEST_OBJ_DIR), "/final.vcd"});
    $dumpvars;
  end
endmodule
