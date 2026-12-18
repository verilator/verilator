// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  class Waiter;
    event ready;
    task wait_ready();
      @ready;
    endtask
  endclass

  Waiter waiter = new;
  bit clk;
  int deferred_reports;
  int waiter_reports;
  int woke;
  int unrelated_ok;

  function void report_deferred();
    deferred_reports++;
  endfunction

  function void report_waiter();
    waiter_reports++;
  endfunction

  always #1 clk = !clk;

  // Process 0: registers deferred assertion flush and waits on @(posedge clk)
  initial begin
    assert #0 (0)
    else report_deferred();
    @(posedge clk);
  end

  // Process 1: unrelated process::self() caller must not emit flushDeferredAsserts()
  initial begin
    process p;
    p = process::self();
    repeat (3) @(negedge clk);
    if (p.status() == process::RUNNING) unrelated_ok = 1;
  end

  // Process 2: registers deferred assertion flush and waits in Waiter::wait_ready()
  initial begin
    #1;
    assert #0 (0)
    else report_waiter();
    waiter.wait_ready();
  end

  // Process 3: unrelated Waiter::wait_ready() caller must not allocate VlProcess
  initial begin
    #1;
    waiter.wait_ready();
    woke++;
  end

  initial begin
    #2;
    ->waiter.ready;
    #6;
    `checkd(deferred_reports, 1);
    `checkd(waiter_reports, 1);
    `checkd(woke, 1);
    `checkd(unrelated_ok, 1);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
