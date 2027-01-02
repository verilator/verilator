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

  int cyc = 0;

  // $dumpfile applies to an earlier $dumpvars in the same time step
  initial begin
    $dumpvars;
    $dumpfile({`STRINGIFY(`TEST_OBJ_DIR), "/dumporder.vcd"});
    cyc = 1;
    #1 cyc = 2;
    #1;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
