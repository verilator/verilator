// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2024-2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface Iface;
  logic clk = 1'b0, inp = 1'b0, io = 1'b0, out = 1'b0, out2;
  clocking cb @(posedge clk);
    input #7 inp;
    output out;
    inout io;
  endclocking
  always @(posedge clk) inp <= 1'b1;
  always #5 clk <= ~clk;
  assign out2 = out;
endinterface

interface IfaceT (
    input bit clk
);
  logic data = 1'b1;

  clocking cb @(posedge clk);
    input data;
  endclocking
endinterface

interface IfaceChild;
  bit clk;
  logic [6:0] data;
  clocking cb @(posedge clk);
    input data;
  endclocking
endinterface

interface IfaceParent;
  IfaceChild child ();
endinterface

module main;
  initial begin
    #6;
    t.mod1.cb.io <= 1'b1;
    t.mod1.cb.out <= 1'b1;
    if (t.mod0.io != 1'b0) $stop;
    if (t.mod1.cb.io != 1'b0) $stop;
    if (t.mod1.cb.inp != 1'b0) $stop;
    @(posedge t.mod0.io) if ($time != 15) $stop;
    if (t.mod0.io != 1'b1) $stop;
    if (t.mod1.cb.io != 1'b0) $stop;
    #1 if (t.mod0.cb.io != 1'b0) $stop;
    if (t.mod1.cb.io != 1'b0) $stop;
    if (t.mod1.cb.inp != 1'b1) $stop;
    #8;
    t.mod0.inp = 1'b0;
    if (t.mod0.cb.inp != 1'b1) $stop;
    @(t.mod1.cb) if ($time != 25) $stop;
    if (t.mod0.cb.inp != 1'b1) $stop;
    t.mod0.inp = 1'b0;
    @(t.mod0.cb) if ($time != 35) $stop;
    if (t.mod0.cb.inp != 1'b0) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end
  initial begin
    @(posedge t.mod0.out) if ($time != 15) $stop;
    if (t.mod1.out2 != 1'b1) $stop;
  end
endmodule

module main_typedef;
  initial begin
    #1 t.clk = 1'b1;
    #1 if (t.vift.cb.data != 1'b1) $stop;
  end
endmodule

module t;
  bit clk = 1'b0;
  typedef virtual IfaceT VifT;
  IfaceT ift (clk);
  VifT vift = ift;
  main main1 ();
  main_typedef main2 ();
  Iface mod0 ();
  virtual Iface mod1 = mod0;

  // Test: clocking input read through a sub-interface of a virtual interface
  IfaceParent parent ();
  virtual IfaceParent vparent = parent;
  initial begin
    parent.child.data = 7'h35;
    #1 parent.child.clk = 1'b1;
    #1 `checkh(vparent.child.cb.data, 7'h35)
    parent.child.data = 7'h4a;
    parent.child.clk = 1'b0;
    #1 parent.child.clk = 1'b1;
    #1 `checkh(vparent.child.cb.data, 7'h4a)
  end
endmodule
