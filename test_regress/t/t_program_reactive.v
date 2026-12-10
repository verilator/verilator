// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// Program threads run in the Reactive region (IEEE 1800-2023 24.3.1), so a
// program thread resuming at a clock edge resumes after that edge, and its next
// wait on the clock is for the following edge. Clock edges are at 5, 15, 25...

interface t_if (
    input bit clk
);
  int cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;

  // For the clocking drive handshake
  logic first = 1'b0;
  logic second = 1'b0;
  int first_cyc = 0;
  int second_cyc = 0;
  clocking cb @(posedge clk);
    output first, second;
  endclocking
  always @(posedge clk) begin
    if (first && first_cyc == 0) first_cyc <= cyc;
    if (second && second_cyc == 0) second_cyc <= cyc;
  end

  // For the clocking drive with an output skew
  logic skewed = 1'b0;
  time skewed_time;
  clocking cbs @(posedge clk);
    output #1 skewed;
  endclocking
  always @(skewed) skewed_time = $time;

  // For the initial ordering
  int order[$];
  initial order.push_back(1);

  // For combinational logic driven by the program
  int comb_in = 0;
  int comb_out;
  assign comb_out = comb_in + 1;

  // For the join resumed by program code killing the last child
  process victim;
  bit joined = 1'b0;
  initial begin
    fork
      begin
        victim = process::self();
        #100;
      end
    join
    joined = 1'b1;
  end

endinterface

package pkg;
  process victim;  // Program process killed by design code

  class driver;
    virtual t_if vif;

    // Class code called from a program thread runs in the Reactive region
    task delay_then_cycle(output time waited);
      time t0;
      #5;
      t0 = $time;
      @(vif.cb);
      waited = $time - t0;
    endtask

    task handshake();
      vif.cb.first <= 1'b1;
      @(vif.cb);
      vif.cb.second <= 1'b1;
    endtask
  endclass
endpackage

program pgm (
    t_if ifc
);
  // Test: combinational logic follows a program write in the same time step
  initial begin
    #42;
    ifc.comb_in = 5;
    @(ifc.comb_out);
    `checkd($time, 42);
    `checkd(ifc.comb_out, 6);
  end

  // Test: design join resumed by program code killing the last child
  initial begin
    #52;
    ifc.victim.kill();
    `checkd(ifc.joined, 1'b0);
    #1;
    `checkd(ifc.joined, 1'b1);
  end

  // Test: wait on a design condition
  initial begin
    wait (ifc.cyc == 3);
    `checkd($time, 25);
  end

  // Test: wait on a condition set by another program thread
  bit flag = 1'b0;
  initial begin
    #33;
    flag = 1'b1;
  end
  initial begin
    wait (flag);
    `checkd($time, 33);
  end

  // Test: empty initial (kept by t_program_reactive_debug)
  initial;

  // Test: initial without timing runs after design initials
  initial ifc.order.push_back(2);
  initial begin
    #1;
    `checkd(ifc.order.size(), 2);
    `checkd(ifc.order[0], 1);
    `checkd(ifc.order[1], 2);
  end

  // Test: #0 resumes after forked processes start
  initial begin
    int started;
    started = 0;
    #30;
    fork
      started = 1;
    join_none
    #0;
    `checkd(started, 1);
  end

  // Test: combinational logic follows a program write after #0
  initial begin
    #62;
    ifc.comb_in = 9;
    #0;
    ifc.comb_in = 11;
    @(ifc.comb_out);
    `checkd($time, 62);
    `checkd(ifc.comb_out, 12);
  end

  // Test: forked child of an initial without other timing
  initial
    fork
      begin
        time t0;
        #5;
        t0 = $time;
        @(ifc.cb);
        `checkd($time - t0, 10);
      end
    join_none

  // Test: join resumed by design code killing the last child
  initial begin
    fork
      begin
        pkg::victim = process::self();
        @(ifc.cb);
        @(ifc.cb);
      end
    join
    `checkd($time, 5);
    `checkd(ifc.cyc, 1);
  end

  // Test: clocking event after a delay ending on a clock edge
  initial begin
    time t0;
    #5;
    t0 = $time;
    @(ifc.cb);
    `checkd($time - t0, 10);
  end

  // Test: edge event after a delay ending on a clock edge
  initial begin
    time t0;
    #5;
    t0 = $time;
    @(posedge ifc.clk);
    `checkd($time - t0, 10);
  end

  // Test: class task with delay and clocking event, via virtual interface
  initial begin
    pkg::driver drv;
    time waited;
    drv = new;
    drv.vif = ifc;
    drv.delay_then_cycle(waited);
    `checkd(waited, 10);
  end

  // Test: forked child of a program thread
  initial begin
    time waited;
    waited = 0;
    fork
      begin
        time t0;
        #5;
        t0 = $time;
        @(ifc.cb);
        waited = $time - t0;
      end
    join_none
    #20;
    `checkd(waited, 10);
  end

  // Test: clocking drive with an output skew lands after the skew
  initial begin
    @(ifc.cbs);
    ifc.cbs.skewed <= 1'b1;
    `checkd(ifc.skewed, 1'b0);
    #2;
    `checkd(ifc.skewed, 1'b1);
    `checkd(ifc.skewed_time, 6);
  end

  // Test: wait fork resumes after the forked children
  initial begin
    #35;
    fork
      #3;
    join_none
    wait fork;
    `checkd($time, 38);
  end

  // Test: clocking drives separated by a clocking event land in successive cycles
  initial begin
    pkg::driver drv;
    drv = new;
    drv.vif = ifc;
    #25;
    drv.handshake();
    #40;
    `checkd(ifc.second_cyc - ifc.first_cyc, 1);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endprogram

module t;
  bit clk = 0;
  always #5 clk = ~clk;

  t_if ifc (clk);
  pgm u_pgm (ifc);

  always @(posedge clk) begin
    if (pkg::victim != null) begin
      pkg::victim.kill();
      pkg::victim = null;
    end
  end
endmodule
