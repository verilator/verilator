// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class cfg_obj;
  int unsigned no_lines = 2;
endclass

interface clk_bfm (
    input logic clk
);
  cfg_obj m_cfg;
  task wait_edges(int count);
    int i;
    for (i = 0; i < count; i++) @(posedge clk);
  endtask
endinterface

package tb_pkg;
  class timing_drv extends timing_lib_pkg::drv_base;
    virtual clk_bfm vif;
    int seen = 0;
    virtual task body();
      repeat (2) begin
        vif.wait_edges(1);
        seen++;
      end
    endtask
  endclass

  class sched_drv extends sched_lib_pkg::drv_base;
    virtual clk_bfm vif;
    time seen_at[$];
    virtual task body();
      repeat (2) begin
        vif.wait_edges(1);
        seen_at.push_back($time);
      end
    endtask
  endclass
endpackage

module t;
  import tb_pkg::*;
  import dyn_lib_pkg::*;
  import event_lib_pkg::*;

  logic clk = 0;

  clk_bfm bfm (clk);
  clk_bfm bfm2 (clk);

  // Constructed at declaration so no handle is null while triggers are
  // evaluated at time zero
  timing_drv td = new;
  sched_drv sd = new;
  waiter w = new;
  notifier n = new;

  initial begin
    // No consumer events after t=15, so only the library's process advances time
    repeat (3) #5 clk = ~clk;
  end

  initial begin
    td.vif = bfm2;
    sd.vif = bfm;
    fork
      td.run();
      begin
        sd.run();
        `checkd(sd.seen_at.size(), 2);
        `checkd(sd.seen_at[0], 5);
        `checkd(sd.seen_at[1], 15);
        sd.wait_served(7);
        `checkd($time, 21);
      end
      begin
        w.start();
        for (int i = 1; i <= 2; ++i) begin
          #4;
          w.req++;
          #0;
          `checkd(w.ack, i);
        end
      end
      begin
        n.start();
        #1;
        n.notify();
        #1;
        `checkd(n.fired, 1);
        `checkd(lib_dpi_add(2, 3), 5);
      end
    join
    `checkd(td.seen, 2);
    $write("*-* All Finished *-*\n");
    $finish;
  end

  initial begin
    #1000;
    $write("%%Error: timed out; shared scheduler starved\n");
    `stop;
  end
endmodule
