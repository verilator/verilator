// DESCRIPTION: Verilator: Accesses through virtual interfaces are seen by the analyses, so
// processes reading and writing members through them are ordered and evaluated again as needed
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface cbus;
  logic [7:0] x;  // In a loop below
endinterface

interface bus;
  logic [7:0] y;
endinterface

interface pbus;
  logic [7:0] y;
endinterface

interface sbus;
  logic [7:0] y;
endinterface

interface lbus;
  logic [7:0] x;
endinterface

interface dbus;
  logic [7:0] y;
endinterface

interface wbus;
  int x1, x2, x3;
endinterface

class Box;
  int f;
endclass

interface cbox;
  Box c;
endinterface

module t;
  bit clk;
  int cyc;
  always #5 clk = ~clk;

  // Combinational logic writing through one virtual interface and reading through another,
  // which may point to the same instance: a loop that scheduling must break, and that settles
  // once 'vb' selects 'ca'. Its values are not checked: IEEE 1800-2023 25.9 does not allow
  // members through virtual interfaces in sensitivity lists, so simulators differ on whether @*
  // is sensitive to them.
  cbus ca (), cb ();
  virtual cbus va = ca, vb = cb;
  logic [7:0] y;
  always @* va.x = y;
  always @* y = vb.x;
  initial #42 vb = ca;

  // A process sensitive to a member through a virtual interface is evaluated again when the
  // member changes. It reads the member, which is not in its sensitivity list, so V3Active does
  // not make it combinational logic.
  bus e ();
  virtual bus ve = e;
  logic [7:0] seen_e;
  always @(ve.y) begin
    seen_e = ve.y * 8'd3;
    if (seen_e > 8'd5) seen_e = seen_e - 8'd1;
  end

  // A blocking write through a virtual interface to some bits in combinational logic, and NBAs
  // to the other bits, which do not overlap
  pbus p ();
  virtual pbus vp = p;
  logic [3:0] lo;
  always @* vp.y[3:0] = lo;

  // A blocking write through a virtual interface to some bits in always_comb must not hide
  // reads of other bits of the same variable from V3StaticPrefix's implicit sensitivities,
  // and must not trigger a fatal UNOPTFLAT warning
  sbus s (), s2_inst ();
  virtual sbus vs2 = s;
  logic [3:0] s_hi;
  logic [3:0] s_vhi;
  always_comb begin
    automatic virtual sbus vs = s;
    vs.y[3:0] = 4'h5;
    s_hi = s.y[7:4];
  end
  always_comb s_vhi = vs2.y[7:4];

  // A combinational cycle solely through virtual interfaces: V3SchedAcyclic cuts the concrete
  // instance variables behind ProxyRd and propagates them to hybrid sensitivities without UNOPTFLAT
  lbus la (), lb ();
  virtual lbus vlb = la;
  always_comb begin
    automatic virtual lbus vla = la;
    vla.x[3:0] = vlb.x[7:4];
  end

  // A read through a virtual interface folded away before V3Dfg, leaving AstHidden::rdsp()
  // without an AstMemberRef: DFG must not delete the referenced variable
  dbus d ();
  virtual dbus vd = d;
  logic [7:0] d_out;
  assign d.y = 8'(cyc);
  always_comb begin
    automatic logic [7:0] zero = 8'd0;
    d_out = zero & vd.y;
  end

  // Writes through a virtual interface between a write and a read of the member, which must not
  // read the first write: an assignment, $sscanf, and a concatenation
  wbus w ();
  virtual wbus vw = w;
  int s1, s2, s3;
  always @(posedge clk) begin
    w.x1 = 5;
    vw.x1 = cyc;
    s1 <= w.x1;
    w.x2 = 5;
    void'($sscanf("7", "%d", vw.x2));
    s2 <= w.x2;
    w.x3 = 5;
    {vw.x3[7:4], vw.x3[3:0]} = 8'h21;
    s3 <= w.x3;
  end

  // A member forced and released, and read through a virtual interface
  bus fo ();
  virtual bus vfo = fo;
  logic [7:0] seen_fo;
  initial begin
    fo.y = 8'd1;
    force fo.y = 8'd2;
    #1 release fo.y;
    fo.y = 8'd3;
    #1 seen_fo = vfo.y;
  end

  // A task that is not inlined, as an argument by reference is not a variable, and that writes
  // through a virtual interface: the handle is its argument, so the task is not impure
  bus ni ();
  virtual bus vni = ni;
  logic [7:0] ra[2];
  task automatic put(virtual bus v, ref logic [7:0] r);
    v.y = r;
  endtask
  initial begin
    ra[1] = 8'd9;
    put(vni, ra[1]);
  end

  // Intra-assignment delay and net delay reading through a virtual interface, plus an NBA
  // target handle captured by V3Timing before the delay and an intra-assignment event control
  bus dly_a (), dly_b (), dly_cfg ();
  virtual bus vdly_hnd = dly_a;
  virtual bus vdly_cfg = dly_cfg;
  logic [7:0] ev_out;
  wire #(vdly_cfg.y != 8'd0 ? 64'd3 : 64'd2) net_dly = clk;
  wire #(vdly_cfg.y != 8'd0 ? 64'd3 : 64'd2) net_dly_decl;
  assign net_dly_decl = clk;
  initial begin
    dly_cfg.y = 8'd1;
    vdly_hnd.y <= #(vdly_cfg.y != 8'd0 ? 64'd4 : 64'd2) 8'd42;
    ev_out <= @(posedge clk) 8'd77;
    vdly_hnd = dly_b;
    #2;
    `checkd(dly_a.y, 8'd0);
    `checkd(dly_b.y, 8'd0);
    #4;
    `checkd(dly_a.y, 8'd42);
    `checkd(dly_b.y, 8'd0);
  end

  // Chained member writes through a class handle stored in an interface accessed via a virtual
  // interface: the handle member is read (not written) even on an LHS
  cbox cb_inst ();
  virtual cbox vcb = cb_inst;
  Box box0 = new, box1 = new;
  initial begin
    cb_inst.c = box0;
    vcb.c.f <= #2 55;
    cb_inst.c = box1;
    #3;
    `checkd(box0.f, 55);
    `checkd(box1.f, 0);
    vcb.c.f = 66;
    `checkd(box1.f, 66);
  end

  // Unrolled loops reading and writing through a virtual interface while the underlying member
  // has a constant binding: V3Unroll must not substitute into AstHidden::rdsp() and must
  // invalidate bindings on hidden writes
  wbus uw ();
  virtual wbus vuw = uw;
  int unroll_r, unroll_rw;
  bit unroll_en = 1'b1;
  initial begin
    uw.x1 = 5;
    for (int i = 0; i < 2; ++i) unroll_r += vuw.x1;
    uw.x1 = 5;
    for (int i = 0; i < 2; ++i) begin
      if (unroll_en) unroll_rw += vuw.x1;
      vuw.x1 = i + 10;
      unroll_rw += uw.x1;
    end
    `checkd(unroll_r, 10);
    `checkd(unroll_rw, 36);
  end

  // A process sensitive to @(act_a) writing through a virtual interface before reading another
  // instance must not be promoted to combinational logic by V3Active
  bus act_e (), act_f ();
  virtual bus vact = act_f;
  logic [7:0] act_a, act_z;
  always @(act_a) begin
    vact.y = act_a;
    act_z = act_e.y;
  end
  initial begin
    #1 act_a = 8'd1;
    #1 act_e.y = 8'd5;
    #1 `checkd(act_z, 8'd0);
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;
    cb.x = 8'(cyc);
    e.y <= 8'(cyc);
    lo <= 4'(cyc);
    p.y[7:4] <= 4'(cyc);
    s.y[7:4] <= 4'(cyc);
    la.x[7:4] <= 4'(cyc);
  end

  always @(negedge clk) begin
    if (cyc >= 1) begin
      `checkd(seen_e, e.y * 8'd3 > 8'd5 ? e.y * 8'd3 - 8'd1 : e.y * 8'd3);
      `checkd(p.y, {4'(cyc - 1), 4'(cyc - 1)});
      `checkd(s_hi, 4'(cyc - 1));
      `checkd(s_vhi, 4'(cyc - 1));
      `checkd(s.y[3:0], 4'h5);
      `checkd(la.x[3:0], 4'(cyc - 1));
      `checkd(d_out, 8'd0);
      `checkd(s1, cyc - 1);
      `checkd(s2, 7);
      `checkd(s3, 33);
      `checkd(seen_fo, 8'd3);
      `checkd(ni.y, 8'd9);
      `checkd(ev_out, 8'd77);
      if (cyc >= 2) `checkd(net_dly, 1'b1);
    end
    if (cyc == 10) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
