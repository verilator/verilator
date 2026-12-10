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

  // Test: a process waiting on the variable
  int n_z = 0;
  initial forever @(z) n_z += 1;
  initial #10 `checkd(n_z, 0);

  // Test: the variable or-ed with an event that is never triggered
  event e;
  int n_or = 0;
  initial forever @(e or z) n_or += 1;
  initial #10 `checkd(n_or, 0);

  // Test: a net driven by such a variable
  logic y = 1'b1;
  wire w;
  assign w = y;
  int n_w = 0;
  initial forever @(w) n_w += 1;
  initial #10 `checkd(n_w, 0);

  // Test: the process also reads the variable outside the event control, first
  int n_rd = 0;
  initial begin
    n_rd = int'(z);
    forever @(z) n_rd += 1;
  end
  initial #10 `checkd(n_rd, 0);

  // Test: a static process sensitive to the variable
  int n_always = 0;
  always @(z) n_always += 1;
  initial #10 `checkd(n_always, 0);

  initial begin
    #20;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
