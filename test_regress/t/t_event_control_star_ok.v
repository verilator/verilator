// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Hyeonggyu Kim
// SPDX-License-Identifier: CC0-1.0

// 'always @*' forms that do not suspend the process must not warn ALWNOWAIT.

module t;
  logic a;
  logic b;
  logic c;
  logic d;
  logic e;
  logic f;

  // Explicit sensitivity list with a delay is fine
  always @(a) b = #1 a;

  // 'fork ... join_none' does not suspend the parent process
  always @* begin
    fork
      #1 c = a;
    join_none
  end

  // Constant wait conditions are removed and do not suspend
  /* verilator lint_off WAITCONST */
  always @* begin
    wait (1);
    d = a;
  end
  always @* begin
    wait (1 == 1);  // Constant after folding
    d = a;
  end
  /* verilator lint_on WAITCONST */
  always @* begin
    wait (0);
    e = a;
  end

  // A called task without a timing control is fine
  function automatic logic nop(input logic x);
    return x;
  endfunction
  always @* f = nop(a);

  // Mutually recursive tasks without a timing control are fine (cycle guard)
  function automatic logic rec_a(input logic x);
    return x ? rec_b(x) : x;
  endfunction
  function automatic logic rec_b(input logic x);
    return rec_a(x);
  endfunction
  always @* f = rec_a(a);

  initial begin
    a = 1'b0;
    #10 a = 1'b1;
    #10;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
