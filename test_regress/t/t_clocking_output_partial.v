// DESCRIPTION: Verilator: Synchronous drives of some bits of a clockvar keep the other bits
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Hajime Noborito
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface ifc (
    input logic clk
);
  logic [7:0] sig = 8'h00;
  clocking cb @(posedge clk);
    output sig;
  endclocking
endinterface

class driver;
  virtual ifc vi;
  function new(virtual ifc vi);
    this.vi = vi;
  endfunction
  task drive(logic [3:0] v);
    vi.cb.sig[3:0] <= v;
  endtask
endclass

module t;
  logic clk = 0;
  always #5 clk = ~clk;

  typedef struct packed {
    logic [3:0] hi;
    logic [3:0] lo;
  } pair_t;

  logic [7:0] proc = 8'h00;  // Other bits written by a procedural assignment
  logic [7:0] nba = 8'h00;  // Other bits written by an NBA at the same edge
  logic [7:0] skewed = 8'h00;  // Output skew
  logic [7:0] late = 8'h00;  // Output skew longer than the clock period
  logic [15:0] cyc = 16'h0000;  // Cycle delays, index changed while waiting
  logic [7:0] multi = 8'h00;  // Several drives in one clocking event
  pair_t pair = '0;  // Member of a packed struct
  logic [3:0] unp[2] = '{4'h0, 4'h0};  // Unpacked, driven whole
  logic [3:0] unps[2] = '{4'h0, 4'h0};  // Unpacked with output skew, driven whole

  clocking cb @(posedge clk);
    output proc, nba, cyc, multi, pair, unp;
  endclocking
  clocking cbs @(posedge clk);
    output #2 skewed, unps;
  endclocking
  clocking cbl @(posedge clk);
    output #12 late;
  endclocking

  ifc i (.clk(clk));
  driver drv = new(i);

  always @(posedge clk) begin
    cb.nba[3:0] <= nba[3:0] + 4'h1;
    nba[7:4] <= nba[7:4] + 4'h1;
  end

  int index = 0;

  initial begin
    #1 proc = 8'hf0;
    skewed = 8'hf0;
    multi = 8'hff;
    pair = '{hi: 4'ha, lo: 4'h0};
    i.sig = 8'hc0;
    @(posedge clk);  // t=5
    cb.proc[3:0] <= 4'h1;
    cbs.skewed[3:0] <= 4'h2;
    cb.pair.lo <= 4'h3;
    drv.drive(4'h4);
    multi[7:4] <= 4'h0;
    cb.multi[3:2] <= 2'b11;
    cb.multi[1:0] <= 2'b10;
    cb.multi[2] <= 1'b0;
    cb.unp <= '{4'h6, 4'h7};
    cbs.unps <= '{4'h8, 4'h9};
    #1 skewed[7:4] = 4'h5;  // During the skew, kept by the drive at t=7
    @(negedge clk);  // t=10
    `checkh(proc, 8'hf1);
    `checkh(nba, 8'h11);
    `checkh(skewed, 8'h52);
    `checkh(multi, 8'h0a);
    `checkh(pair, 8'ha3);
    `checkh(i.sig, 8'hc4);
    `checkh(unp[0], 4'h6);
    `checkh(unp[1], 4'h7);
    `checkh(unps[0], 4'h8);
    `checkh(unps[1], 4'h9);
    // Driving the same value again after another assignment drives it again
    proc = 8'hff;
    @(posedge clk) cb.proc[3:0] <= 4'h1;
    @(negedge clk);  // t=20
    `checkh(proc, 8'hf1);
    `checkh(nba, 8'h22);
    // Each cycle delay applies the bits selected when the drive was issued
    cyc = 16'hffff;
    for (int n = 1; n <= 2; n++) begin
      cb.cyc[index+:4] <= ##(n + 1) 4'(n);
      index += 4;
    end
    @(negedge clk);  // t=30
    `checkh(cyc, 16'hffff);
    @(negedge clk);  // t=40
    `checkh(cyc, 16'hfff1);
    cyc[15:8] = 8'hab;
    @(negedge clk);  // t=50
    `checkh(cyc, 16'hab21);
    `checkh(nba, 8'h55);
    // Each drive keeps its own bits and values while the previous one is still pending
    @(posedge clk) cbl.late[3:0] <= 4'h1;  // t=55, applied at t=67
    @(posedge clk) cbl.late[7:4] <= 4'h2;  // t=65, applied at t=77
    #3;  // t=68
    `checkh(late, 8'h01);
    #10;  // t=78
    `checkh(late, 8'h21);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
