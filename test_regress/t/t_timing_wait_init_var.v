// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// A variable with only a declaration initializer has its value before any process starts, so a
// process waiting on a change of it is not woken at time 0 (IEEE 1800-2023 6.8).

module t;
  logic z = 1'b0;
  logic y = 1'b1;
  wire w;
  assign w = y;
  event e;

  int n_z = 0;
  int n_or = 0;
  int n_w = 0;
  int n_always = 0;

  initial forever @(z) ++n_z;
  initial forever @(e or z) ++n_or;
  initial forever @(w) ++n_w;
  always @(z) ++n_always;

  initial begin
    #10;
    `checkd(n_z, 0);
    `checkd(n_or, 0);
    `checkd(n_w, 0);
    `checkd(n_always, 0);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
