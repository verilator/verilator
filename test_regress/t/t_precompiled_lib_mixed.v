// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class sched_drv extends sched_lib_pkg::drv_base;
  virtual task body();
    #2;
    pkg_only::bump(1);
  endtask
endclass

module t;
  import dyn_lib_pkg::*;
  import event_lib_pkg::*;

  sched_drv sd = new;
  waiter w = new;
  notifier n = new;

  initial begin
    `checkd(pkg_only::counter, 3);
    fork
      begin
        sd.run();
        `checkd($time, 2);
        sd.wait_served(2);
        `checkd($time, 6);
      end
      begin
        w.start();
        #1;
        w.req++;
        #0;
        `checkd(w.ack, 1);
      end
      begin
        n.start();
        #1;
        n.notify();
        #1;
        `checkd(n.fired, 1);
      end
    join
    `checkd(pkg_only::counter, 4);
    pkg_only::bump(3);
    `checkd(pkg_only::counter, 7);
    $write("*-* All Finished *-*\n");
    $finish;
  end

  initial begin
    #1000;
    $write("%%Error: timed out; shared scheduler starved\n");
    `stop;
  end
endmodule
