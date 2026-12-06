// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class EventHolder;
  event ev;
  int hits = 0;

  task wait_ev();
    @(ev);
    hits = hits + 1;
  endtask

  task fire_then_wait();
    ->ev;
    @(ev);
    hits = hits + 1;
  endtask
endclass

module t;

  // Test 1: issue #9397 reproducer - dynamic @(ev or posedge local_clk) after ->ev
  // must not clear ev before static always @(ev) observes it, and must not wake
  // on the ->ev that happened prior to entering @(...).
  event ev_repro;
  int watcher_hits = 0;
  int rearm_done = 0;

  always @(ev_repro) begin
    watcher_hits = watcher_hits + 1;
  end

  task automatic fire_then_rearm(input int d, input logic local_clk);
    if (d > 0) fire_then_rearm(d - 1, ~local_clk);
    ->ev_repro;
    @(ev_repro or posedge local_clk);
    rearm_done = rearm_done + 1;
  endtask

  initial begin
    #1;
    fire_then_rearm(0, 1'b0);
  end

  initial begin
    #2;
    `checkd(watcher_hits, 1);
    `checkd(rearm_done, 0);
    #1;
    ->ev_repro;
    #1;
    `checkd(watcher_hits, 2);
    `checkd(rearm_done, 1);
  end

  // Test 2: already-suspended dynamic waiter wakes when another process fires ->ev
  // and immediately enters its own dynamic wait, while the newly-entered waiter waits.
  // Also covers multiple events in a single dynamic sensitivity list.
  event ev_multi;
  event ev_other;
  int pre_waiter_hits = 0;
  int post_waiter_hits = 0;

  task automatic wait_dyn(input int d, input logic local_clk, output int hits);
    if (d > 0) wait_dyn(d - 1, ~local_clk, hits);
    @(ev_multi or ev_other or posedge local_clk);
    hits = hits + 1;
  endtask

  task automatic fire_then_wait_dyn(input int d, input logic local_clk, output int hits);
    if (d > 0) fire_then_wait_dyn(d - 1, ~local_clk, hits);
    ->ev_multi;
    @(ev_multi or ev_other or posedge local_clk);
    hits = hits + 1;
  endtask

  initial begin
    fork
      wait_dyn(0, 1'b0, pre_waiter_hits);
      begin
        #10;
        fire_then_wait_dyn(0, 1'b0, post_waiter_hits);
      end
    join_none
    #12;
    `checkd(pre_waiter_hits, 1);
    `checkd(post_waiter_hits, 0);
    #2;
    ->ev_other;
    #1;
    `checkd(post_waiter_hits, 1);
  end

  // Test 3: dynamic wait inside a class method does not starve an existing
  // waiter on the same class event, nor spuriously wake on a pre-existing fire.
  EventHolder h1;

  initial begin
    h1 = new;
    ->h1.ev;
    #20;

    fork
      h1.wait_ev();
      begin
        #1;
        h1.fire_then_wait();
      end
    join_none

    #3;
    `checkd(h1.hits, 1);

    ->h1.ev;
    #1;
    `checkd(h1.hits, 2);

    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
