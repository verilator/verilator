// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Cameron Waite
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// Test for null pointer dereference when sensitivity expressions reference
// class members. Verilator evaluates trigger expressions at simulation start,
// even for tasks that haven't been called yet. This caused null pointer
// dereference when accessing class_handle.event or class_handle.vif.signal
// because the task parameter didn't have a valid value yet.
//
// Also tests "instant fall-through" scenario: events triggered at time 0
// (same timestep as class construction) should still be detected.

interface my_if;
  logic sig;
endinterface

package my_pkg;

  class my_driver;
    virtual my_if vif;
    event my_event;

    function new(virtual my_if vif_in);
      vif = vif_in;
    endfunction
  endclass

  // Task with sensitivity expressions on class member event and signals
  task automatic my_task(my_driver drv, output int ev_cnt, pos_cnt, neg_cnt);
    my_driver h = drv;

    if (h == null) begin
      $display("Error: drv is NULL!");
      $finish;
    end

    fork
      begin
        // Wait on class member event - previously caused null deref
        @(h.my_event);
        ev_cnt++;
      end
      begin
        // Wait on posedge through virtual interface - previously caused null deref
        @(posedge h.vif.sig);
        pos_cnt++;
      end
      begin
        // Wait on negedge through virtual interface - previously caused null deref
        @(negedge h.vif.sig);
        neg_cnt++;
      end
      begin
        #10;
        ->h.my_event;
        #10;
        h.vif.sig = 1;
        #10;
        h.vif.sig = 0;
      end
    join
  endtask

endpackage

module t;
  my_if intf ();
  my_pkg::my_driver drv;
  virtual my_if vif;

  int event_count;
  int posedge_count;
  int negedge_count;

  // Counter for instant (time 0) event detection
  int instant_event_count = 0;

  // Test "instant fall-through": sensitivity on class member event at module level
  // This always block is evaluated at elaboration when drv is still null.
  // After construction, events triggered at time 0 should still be detected.
  always @(drv.my_event) begin
    instant_event_count++;
  end

  // Sensitivity through a virtual interface that is null until the initial block below sets it.
  // The NBA keeps the process clocked, rather than combinational.
  int vif_sig_count = 0;
  always @(vif.sig) if ($time > 0) vif_sig_count <= vif_sig_count + 1;
  // Two changes, at times 40 and 50, by the task called below
  initial begin
    #60;
    if (vif_sig_count != 2) begin
      $display("%%Error: vif_sig_count = %0d, expected 2", vif_sig_count);
      $stop;
    end
  end

  // Edge event control on a class handle is not legal per IEEE 1800-2023 9.4.2,
  // but other simulators accept it; it is treated as 'edge' with a NONSTD warning
  int handle_edge_count = 0;
  always @(posedge drv) handle_edge_count++;
  always @(negedge drv) handle_edge_count++;

  // Construct the class at time 0
  initial begin
    vif = intf;
    drv = new(vif);
    intf.sig = 0;
  end

  // Trigger event at time 0 (same timestep as construction) - "instant fall-through"
  // Use #0 to ensure construction happens first in delta cycle ordering
  initial begin
    #0;
    ->drv.my_event;
  end

  // Call the task later - trigger expressions were evaluated before this
  initial begin
    event_count = 0;
    posedge_count = 0;
    negedge_count = 0;

    #20;
    my_pkg::my_task(drv, event_count, posedge_count, negedge_count);

    // Verify all triggers occurred
    if (event_count != 1) begin
      $display("%%Error: event_count = %0d, expected 1", event_count);
      $stop;
    end
    if (posedge_count != 1) begin
      $display("%%Error: posedge_count = %0d, expected 1", posedge_count);
      $stop;
    end
    if (negedge_count != 1) begin
      $display("%%Error: negedge_count = %0d, expected 1", negedge_count);
      $stop;
    end

    // Verify instant fall-through worked (time 0 event was detected)
    // We expect 2: one from time 0, one from the task at time 30
    if (instant_event_count != 2) begin
      $display("%%Error: instant_event_count = %0d, expected 2", instant_event_count);
      $display("%%Error: Instant fall-through failed - events at time 0 were missed!");
      $stop;
    end
  end

  // An event control that does not dereference a null handle, due to short circuiting, sees
  // every change of its value, also when the handle becomes null
  class Flag;
    bit b = 0;
  endclass
  class FlagWatcher;
    Flag h;
    int any_count = 0;
    int pos_count = 0;
    task watch_any();
      forever begin
        @(h == null || h.b);
        ++any_count;
      end
    endtask
    task watch_pos();
      forever begin
        @(posedge (h == null || h.b));
        ++pos_count;
      end
    endtask
  endclass
  FlagWatcher watcher = new;
  Flag flag;
  int flag_any_count = 0;
  int flag_pos_count = 0;
  always @(flag == null || flag.b) flag_any_count++;
  always @(posedge (flag == null || flag.b)) flag_pos_count++;
  initial begin
    fork
      watcher.watch_any();
      watcher.watch_pos();
    join_none
    #1;
    watcher.h = new;  // 1 -> 0
    flag = new;
    #1;
    watcher.h.b = 1;  // 0 -> 1
    flag.b = 1;
    #1;
    watcher.h.b = 0;  // 1 -> 0
    flag.b = 0;
    #1;
    watcher.h = null;  // 0 -> 1
    flag = null;
    #1;
    `checkd(watcher.any_count, 4);
    `checkd(watcher.pos_count, 2);
    `checkd(flag_any_count, 4);
    `checkd(flag_pos_count, 2);
  end

  // A conditional dereferences only the handle of the selected branch, so it sees every change
  // of its value, also when the handle becomes null
  class Word;
    bit [6:0] x = 0;
  endclass
  Word word;
  Word word_sel = new;
  int word_count = 0;
  int word_sel_count = 0;
  always @(word == null ? 7'h05 : word.x) word_count++;
  always @(word_sel.x == 7'h01 ? 7'h06 : 7'h07) word_sel_count++;
  initial begin
    #1 word = new;  // 5 -> 0
    #1 word.x = 7'h05;  // 0 -> 5
    #1 word = null;  // 5 -> 5
    #1 word = new;  // 5 -> 0
    word_sel.x = 7'h01;  // 7 -> 6
    #1 word_sel.x = 7'h02;  // 6 -> 7
    #1;
    `checkd(word_count, 3);
    `checkd(word_sel_count, 2);
  end

  // An iff condition stays false when dereferencing a null interface and short-circuits when
  // guarded.
  my_if iff_if_lo ();
  my_if iff_if_hi ();
  virtual my_if iff_vif;
  logic iff_clk = 1'b0;
  int iff_or_cnt = 0;
  int iff_deref_cnt = 0;
  always @(posedge iff_clk iff (iff_vif == null || iff_vif.sig)) iff_or_cnt <= iff_or_cnt + 1;
  always @(posedge iff_clk iff iff_vif.sig) iff_deref_cnt <= iff_deref_cnt + 1;
  initial begin
    iff_if_lo.sig = 1'b0;
    iff_if_hi.sig = 1'b1;
    iff_vif = iff_if_lo;
    #1;
    iff_clk = 1'b1;
    #1;
    iff_clk = 1'b0;
    #1;
    `checkd(iff_or_cnt, 0);
    `checkd(iff_deref_cnt, 0);

    iff_vif = null;
    #1;
    iff_clk = 1'b1;
    #1;
    iff_clk = 1'b0;
    #1;
    `checkd(iff_or_cnt, 1);
    `checkd(iff_deref_cnt, 0);

    iff_vif = iff_if_hi;
    #1;
    iff_clk = 1'b1;
    #1;
    iff_clk = 1'b0;
    #1;
    `checkd(iff_or_cnt, 2);
    `checkd(iff_deref_cnt, 1);
  end

  // Sensitivity on a built-in RNG method does not fault while the handle is null.
  Flag rs_h;
  int rs_cnt = 0;
  always @(rs_h.get_randstate() != "") if ($time > 0) rs_cnt <= rs_cnt + 1;
  initial begin
    #1;
    `checkd(rs_cnt, 0);
    rs_h = new();
    #1;
    `checkd(rs_cnt, 1);
  end

  initial begin
    #100;
    // Each treated as 'edge', so each fires on construction
    if (handle_edge_count != 2) begin
      $display("%%Error: handle_edge_count = %0d, expected 2", handle_edge_count);
      $stop;
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
