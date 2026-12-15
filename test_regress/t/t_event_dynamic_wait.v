// DESCRIPTION: Verilator: dynamic wait on stale class event
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

class EventHolder;
  event ev;
  time t_wait = '0;

  task wait_once;
    @ev;
    t_wait = $time;
  endtask
endclass

class IffEventHolder;
  event ev;
  bit ready;
  time t_wait = '0;

  task wait_ready;
    @(ev iff ready);
    t_wait = $time;
  endtask
endclass

module t;
  EventHolder h;

  // later_wait: a static sensitivity must not wake on triggers fired before it selects the event
  EventHolder observed = new;
  int static_wakes;
  int static_h_wakes;
  always @(observed.ev) static_wakes++;
  always @(h.ev) static_h_wakes++;

  // iff_wait: static sensitivities on the same event, with and without the condition
  IffEventHolder iff_h = new;
  int static_iff_wakes;
  int static_all_wakes;
  always @(iff_h.ev iff iff_h.ready) static_iff_wakes++;
  always @(iff_h.ev) static_all_wakes++;

  initial begin
    begin : stale_trigger
      // A wait must only be woken by a trigger fired after it starts
      h = new;
      ->h.ev;
      #10;

      fork
        begin
          #10 ->h.ev;
        end
        begin
          h.wait_once;
        end
      join

      if (h.t_wait != 20) begin
        $display("%%Error: wait time=%0d expected=20", h.t_wait);
        $stop;
      end
    end

    begin : later_wait
      // A wait started after a trigger must not hide it from an earlier waiter
      int old_wakes;
      time old_wake_time;
      h = new;
      fork
        begin
          h.wait_once;
          old_wakes++;
          old_wake_time = $time;
        end
      join_none
      #1;  // Main blocks, so the forked waiter starts and registers on @ev
      static_h_wakes = 0;
      ->h.ev;  // Old waiter must wake at t=21
      fork
        #1 ->h.ev;  // Wakes main at t=22
      join_none
      h.wait_once;  // New waiter must not see the t=21 trigger
      `checkd($time, 22);
      `checkd(old_wakes, 1);
      `checkd(old_wake_time, 21);
      `checkd(static_wakes, 0);
      observed = h;
      #1;
      `checkd(static_wakes, 0);
      `checkd(static_h_wakes, 2);  // Static sensitivity also sees the trigger before the new wait
    end

    begin : iff_wait
      // An iff wait must not wake on a trigger fired while its condition was false
      fork
        iff_h.wait_ready;
      join_none
      #1 ->iff_h.ev;  // Not ready, so this trigger is ignored
      #1 iff_h.ready = 1;  // Must not wake on the ignored trigger
      #1 ->iff_h.ev;  // Wakes the waiter at t=26
      fork
        #1 ->iff_h.ev;
      join_none
      @(iff_h.ev iff iff_h.ready);
      `checkd($time, 27);
      #1;
      `checkd(iff_h.t_wait, 26);
      `checkd(static_iff_wakes, 2);
      `checkd(static_all_wakes, 3);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
