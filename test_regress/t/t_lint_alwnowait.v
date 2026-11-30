// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Hyeonggyu Kim
// SPDX-License-Identifier: CC0-1.0

module t;
  logic a;

  // Delay directly in the always @*
  logic q;
  always @* if (a) q <= #5 ~q;

  // Timing control in a called (not inlined) task
  class waiter;
    task wait5();
      #5;
    endtask
    task outer();
      wait5();
    endtask
  endclass
  waiter w = new;
  always @* if (a) w.wait5();
  // Timing control in a task called through another task
  always @* if (a) w.outer();

  // A task in a call cycle must still be reported when a cycle partner suspends
  task cyc_a();
    cyc_c();
    cyc_b();
  endtask
  task cyc_b();
    cyc_a();
  endtask
  task cyc_c();
    #1;
  endtask
  always @* if (a) cyc_a();
  always @* if (a) cyc_b();

  // Forms that do not suspend the process must not warn:

  // Explicit sensitivity list with a delay is fine
  logic b;
  always @(a) b = #1 a;

  // 'fork ... join_none' does not suspend the parent process
  logic c;
  always @* begin
    fork
      #1 c = a;
    join_none
  end

  // Constant wait conditions are removed and do not suspend
  logic d;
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
  logic e;
  always @* begin
    wait (0);
    e = a;
  end

  // A called task without a timing control is fine
  logic f;
  function automatic logic nop(input logic x);
    return x;
  endfunction
  always @* f = nop(a);

  // Mutually recursive tasks without a timing control are fine (cycle guard)
  logic g;
  function automatic logic rec_a(input logic x);
    return x ? rec_b(x) : x;
  endfunction
  function automatic logic rec_b(input logic x);
    return rec_a(x);
  endfunction
  always @* g = rec_a(a);
endmodule
