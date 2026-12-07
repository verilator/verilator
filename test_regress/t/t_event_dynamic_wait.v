// DESCRIPTION: Verilator: dynamic wait on named events
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class EventHolder;
  event ev;
  time t_wait = '0;
  int hits = 0;

  task wait_once;
    @ev;
    t_wait = $time;
  endtask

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
  // Test: always @(ev) observes a ->ev that runs just before a dynamic
  // @(ev or posedge local_clk), and that dynamic wait does not wake on it.
  event ev_repro;
  int watcher_hits = 0;
  int rearm_done = 0;

  always @(ev_repro) watcher_hits = watcher_hits + 1;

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

  // Test: an already-suspended dynamic waiter wakes when another process fires
  // ->ev and immediately enters its own multi-event dynamic wait, while the
  // newly-entered waiter waits for a subsequent event.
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

  // Test: a class-method event wait ignores a prior ->h.ev from an earlier
  // timestep, and an already-waiting class-method waiter observes a ->ev
  // followed immediately by another class-method wait on the same event.
  EventHolder h;
  EventHolder h2;

  initial begin
    h = new;
    ->h.ev;
    #10;
    fork
      #10 ->h.ev;
      h.wait_once;
    join
    `checkd(h.t_wait, 20);

    h2 = new;
    fork
      h2.wait_ev();
      begin
        #1;
        h2.fire_then_wait();
      end
    join_none
    #3;
    `checkd(h2.hits, 1);
    ->h2.ev;
    #1;
    `checkd(h2.hits, 2);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
