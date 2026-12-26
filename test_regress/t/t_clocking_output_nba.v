// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Andrei Girjoaba
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// A clocking block output on an interface signal that the design drives with
// a non-blocking assignment. The generated clocking drive runs at the clocking
// event plus the output skew only, so it is no combinational blocking
// assignment and must not raise BLKANDNBLK. A drive issued between two
// clocking events is applied at the next event plus the skew, after the
// non-blocking assignment of that event (IEEE 1800-2023 14.16).

interface ifc (
    input logic clk
);
  logic valid;
  logic ready;
  clocking cbm @(posedge clk);
    default input #1step output #1;
    input ready;
    output valid;
  endclocking
  clocking cbs @(posedge clk);
    default input #1step output #1;
    input valid;
    output ready;
  endclocking
endinterface

// A drive of some bits of a clockvar through a virtual interface keeps the other bits
interface part_ifc (
    input logic clk
);
  logic [6:0] sig = 7'h00;
  clocking cb @(posedge clk);
    output sig;
  endclocking
endinterface

class part_driver;
  virtual part_ifc vi;
  function new(virtual part_ifc vi);
    this.vi = vi;
  endfunction
  task drive(logic [2:0] v);
    vi.cb.sig[3:1] <= v;
  endtask
endclass

module dut (
    input logic clk,
    input logic rst,
    ifc i
);
  // The design toggles valid every cycle
  always @(posedge clk) begin
    if (rst) i.valid <= 1'b0;
    else i.valid <= ~i.valid;
  end
endmodule

class driver;
  virtual ifc vi;
  function new(virtual ifc vi);
    this.vi = vi;
  endfunction
  task reset_s;
    vi.cbs.ready <= 1'b0;
  endtask
  task drive_m;
    vi.cbm.valid <= 1'b1;
  endtask
endclass

module t;
  logic clk = 0;
  initial forever #5 clk = ~clk;
  logic rst = 1;
  ifc i (clk);
  dut u (
      .clk,
      .rst,
      .i
  );
  driver drv = new(i);
  int partial_done = 0;  // Cases below of drives of some bits that completed

  initial begin
    drv.reset_s();  // applied at the clocking event t=5 plus the skew
    @(negedge clk) `checkh(i.ready, 1'b0);  // t=10
    rst = 0;
    @(negedge clk) `checkh(i.valid, 1'b1);  // t=20: toggled at t=15
    @(negedge clk) `checkh(i.valid, 1'b0);  // t=30
    @(negedge clk) `checkh(i.valid, 1'b1);  // t=40
    drv.drive_m();  // applied at the clocking event t=45 plus the skew
    @(negedge clk) `checkh(i.valid, 1'b1);  // t=50: the drive won over the toggle to 0
    @(negedge clk) `checkh(i.valid, 1'b0);  // t=60: toggled 1 -> 0 at t=55
    @(negedge clk) `checkh(i.valid, 1'b1);  // t=70
    `checkd(partial_done, 13);
    $write("*-* All Finished *-*\n");
    $finish;
  end

  // Drives of some bits of a clockvar assign only those bits

  // The other bits keep a procedural assignment, also when the same value is driven again
  logic [6:0] proc = 7'h00;
  clocking cb_proc @(posedge clk);
    output proc;
  endclocking
  initial begin
    #1 proc = 7'h70;
    @(posedge clk) cb_proc.proc[3:1] <= 3'b101;  // t=5
    @(negedge clk) `checkh(proc, 7'h7a);  // t=10
    proc = 7'h7f;
    @(posedge clk) cb_proc.proc[3:1] <= 3'b101;  // t=15
    @(negedge clk) `checkh(proc, 7'h7b);  // t=20
    ++partial_done;
  end

  // Ascending range with non-zero bounds
  // verilator lint_off ASCRANGE
  logic [1:15] asc = 15'h0000;
  // verilator lint_on ASCRANGE
  clocking cb_asc @(posedge clk);
    output asc;
  endclocking
  initial begin
    #1 asc = 15'h7fff;
    @(posedge clk) cb_asc.asc[3:5] <= 3'b010;  // t=5
    @(negedge clk) `checkh(asc, 15'h6bff);  // t=10
    ++partial_done;
  end

  // The other bits keep an NBA of the same clocking event
  logic [6:0] nba = 7'h00;
  clocking cb_nba @(posedge clk);
    output nba;
  endclocking
  always @(posedge clk) begin
    cb_nba.nba[2:0] <= nba[2:0] + 3'h1;
    nba[6:3] <= nba[6:3] + 4'h1;
  end
  initial begin
    @(negedge clk) `checkh(nba, 7'h09);  // t=10
    @(negedge clk) `checkh(nba, 7'h12);  // t=20
    ++partial_done;
  end

  // The other bits keep an assignment made during the output skew
  logic [6:0] skewed = 7'h00;
  clocking cb_skew @(posedge clk);
    output #2 skewed;
  endclocking
  initial begin
    #1 skewed = 7'h70;
    @(posedge clk) cb_skew.skewed[2:0] <= 3'h5;  // t=5, applied at t=7
    #1 skewed[6:4] = 3'h2;  // t=6
    @(negedge clk) `checkh(skewed, 7'h25);  // t=10
    ++partial_done;
  end

  // Each drive keeps its own bits and value while the previous one is pending
  logic [6:0] late = 7'h00;
  clocking cb_late @(posedge clk);
    output #12 late;
  endclocking
  initial begin
    @(posedge clk) cb_late.late[2:0] <= 3'h1;  // t=5, applied at t=17
    @(posedge clk) cb_late.late[6:3] <= 4'h2;  // t=15, applied at t=27
    #3 `checkh(late, 7'h01);  // t=18
    #10 `checkh(late, 7'h11);  // t=28
    ++partial_done;
  end

  // A cycle delay applies the bits selected when the drive was issued
  logic [14:0] cyc = 15'h0000;
  int cyc_index;
  clocking cb_cyc @(posedge clk);
    output cyc;
  endclocking
  initial begin
    cyc = 15'h7fff;
    cyc_index = 1;
    @(negedge clk);  // t=10
    for (int n = 1; n <= 2; ++n) begin
      cb_cyc.cyc[cyc_index+:3] <= ##(n + 1) 3'(n);  // Applied at t=25 and t=35
      cyc_index += 3;
    end
    @(negedge clk) `checkh(cyc, 15'h7fff);  // t=20
    @(negedge clk) `checkh(cyc, 15'h7ff3);  // t=30
    cyc[14:8] = 7'h2b;
    @(negedge clk) `checkh(cyc, 15'h2ba3);  // t=40
    ++partial_done;
  end

  // Several drives of one clocking event, with overlapping bits
  logic [6:0] multi = 7'h00;
  clocking cb_multi @(posedge clk);
    output multi;
  endclocking
  initial begin
    #1 multi = 7'h7f;
    @(posedge clk);  // t=5
    multi[6:4] <= 3'h0;
    cb_multi.multi[3:2] <= 2'b11;
    cb_multi.multi[1:0] <= 2'b10;
    cb_multi.multi[2] <= 1'b0;
    @(negedge clk) `checkh(multi, 7'h0a);  // t=10
    ++partial_done;
  end

  // Member of a packed struct
  typedef struct packed {
    logic [3:0] hi;
    logic [2:0] lo;
  } pair_t;
  pair_t pair = '0;
  clocking cb_pair @(posedge clk);
    output pair;
  endclocking
  initial begin
    #1 pair = '{hi: 4'ha, lo: 3'h0};
    @(posedge clk) cb_pair.pair.lo <= 3'h3;  // t=5
    @(negedge clk) `checkh(pair, 7'h53);  // t=10
    ++partial_done;
  end

  // Through a virtual interface
  part_ifc pi (.clk(clk));
  part_driver pdrv = new(pi);
  initial begin
    #1 pi.sig = 7'h41;
    @(posedge clk) pdrv.drive(3'b111);  // t=5
    @(negedge clk) `checkh(pi.sig, 7'h4f);  // t=10
    ++partial_done;
  end

  // Indices with side effects are evaluated once per drive
  logic [3:1][4:0] imp = '0;
  int imp_row_calls = 0;
  int imp_bit_calls = 0;
  function automatic int imp_row();
    ++imp_row_calls;
    return imp_row_calls + 1;
  endfunction
  function automatic int imp_bit();
    ++imp_bit_calls;
    return imp_bit_calls * 2;
  endfunction
  clocking cb_imp @(posedge clk);
    output imp;
  endclocking
  initial begin
    @(posedge clk) cb_imp.imp[imp_row()][imp_bit()+:2] <= 2'b11;  // t=5
    @(negedge clk);  // t=10
    `checkh(imp, 15'h0180);
    `checkd(imp_row_calls, 1);
    `checkd(imp_bit_calls, 1);
    ++partial_done;
  end

  // Unpacked clockvars driven whole, without and with an output skew
  logic [2:0] unp[2] = '{3'h0, 3'h0};
  logic [2:0] unps[2] = '{3'h0, 3'h0};
  clocking cb_unp @(posedge clk);
    output unp;
    output #2 unps;
  endclocking
  initial begin
    @(posedge clk);  // t=5
    cb_unp.unp <= '{3'h6, 3'h5};
    cb_unp.unps <= '{3'h3, 3'h1};
    @(negedge clk);  // t=10
    `checkh(unp[0], 3'h6);
    `checkh(unp[1], 3'h5);
    `checkh(unps[0], 3'h3);
    `checkh(unps[1], 3'h1);
    ++partial_done;
  end

  // Unpacked clockvars driven in part assign only those parts: an element, some bits of an
  // element with an output skew, an element of a two-dimensional array after a cycle delay
  logic [2:0] upe[2] = '{3'h0, 3'h0};
  logic [2:0] ups[2] = '{3'h0, 3'h0};
  logic [3:0] upd[2][2] = '{'{4'h0, 4'h0}, '{4'h0, 4'h0}};
  int upe_idx_calls = 0;
  function automatic int upe_idx();
    ++upe_idx_calls;
    return 0;
  endfunction
  clocking cb_upp @(posedge clk);
    output upe, upd;
    output #2 ups;
  endclocking
  initial begin
    @(posedge clk);  // t=5
    cb_upp.upe[upe_idx()] <= 3'h5;
    upe[1] <= 3'h2;
    cb_upp.ups[1][1:0] <= 2'h3;  // applied at t=7
    cb_upp.upd[1][0] <= ##1 4'h9;  // applied at t=15
    #1;  // t=6
    ups[0] = 3'h6;
    ups[1][2] = 1'b1;
    upd[0][1] = 4'h4;
    @(negedge clk);  // t=10
    `checkh(upe[0], 3'h5);
    `checkh(upe[1], 3'h2);
    `checkd(upe_idx_calls, 1);
    `checkh(ups[0], 3'h6);
    `checkh(ups[1], 3'h7);
    @(negedge clk);  // t=20
    `checkh(upd[1][0], 4'h9);
    `checkh(upd[0][1], 4'h4);
    `checkh(upd[0][0], 4'h0);
    `checkh(upd[1][1], 4'h0);
    ++partial_done;
  end

  // A clockvar whose drives are not recorded per bit, an unpacked struct, driven whole
  typedef struct {
    logic [2:0] a;
    logic [2:0] b;
  } us_t;
  us_t us = '{3'h0, 3'h0};
  clocking cb_us @(posedge clk);
    output us;
  endclocking
  initial begin
    @(posedge clk);  // t=5
    cb_us.us <= '{3'h4, 3'h2};
    @(negedge clk);  // t=10
    `checkh(us.a, 3'h4);
    `checkh(us.b, 3'h2);
    ++partial_done;
  end
endmodule
