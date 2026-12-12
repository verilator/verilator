// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

`define STRINGIFY(x) `"x`"

module t;
  int mirror;
  initial begin
    $dumpfile(`STRINGIFY(`TEST_DUMPFILE));
    $dumpvars(0);
    pkg_only::bump(4);
    mirror = pkg_only::counter;
    if (mirror != 7) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
