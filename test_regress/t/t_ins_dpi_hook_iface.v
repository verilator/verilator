// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Interface signals as targets: in an interface inside a module, in several interface
// instances and array elements, and in interfaces nested in an interface. While
// 20 <= $time < 50 (the clock edges at 25, 35 and 45), every read of a bound target sees its
// value XOR the mask of its slot. Unbound instances keep their values.

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

package pkg;
  function automatic bit active();
    return $time >= 20 && $time < 50;
  endfunction
endpackage

interface simple_if;
  logic [7:0] data;
  logic [7:0] shadow;
  assign shadow = data ^ 8'hff;
  modport wr(output data);
  modport rd(input data);
endinterface

module producer (
    simple_if.wr b,
    input logic [7:0] val
);
  always_comb b.data = val;
endmodule

module consumer (
    simple_if.rd b,
    output logic [7:0] q
);
  assign q = b.data ^ 8'h01;
endmodule

module mid (
    input logic [7:0] val,
    output logic [7:0] q,
    output logic [7:0] s
);
  simple_if b ();
  producer p (
      .b(b),
      .val(val)
  );
  consumer c (
      .b(b),
      .q(q)
  );
  assign s = b.shadow;
endmodule

interface inner_if;
  logic [7:0] other;
  logic [7:0] data;
endinterface

interface outer_if;
  logic [7:0] sum;
  inner_if in ();
  inner_if arr[2] ();
  assign sum = in.data + 8'h01;
endinterface

module mid_n (
    input logic [7:0] val,
    output logic [7:0] q,
    output logic [7:0] r,
    output logic [7:0] s
);
  outer_if ob ();
  assign ob.in.other = 8'h00;
  assign ob.in.data = val;
  assign ob.arr[0].other = 8'h00;
  assign ob.arr[0].data = val ^ 8'h40;
  assign ob.arr[1].other = 8'h00;
  assign ob.arr[1].data = val ^ 8'h80;
  assign q = ob.in.data;
  assign r = ob.arr[1].data;
  assign s = ob.sum;
endmodule

module t;
  import pkg::*;

  logic clk = 0;
  int cyc = 0;
  logic [7:0] val;

  always #5 clk = ~clk;

  assign val = 8'h20 + 8'(cyc);

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 7) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  // Test: an interface inside a module, read through a modport (q) and inside the interface
  // (s), and instances of the same interface, one bound (s1) and one not (s2), and the same in
  // an array (arr[0], arr[1])
  logic [7:0] q, s;
  mid m (
      .val(val),
      .q(q),
      .s(s)
  );
  simple_if s1 ();
  simple_if s2 ();
  simple_if arr[2] ();
  producer p1 (
      .b(s1),
      .val(val + 8'h10)
  );
  producer p2 (
      .b(s2),
      .val(val + 8'h20)
  );
  producer pa0 (
      .b(arr[0]),
      .val(val + 8'h30)
  );
  producer pa1 (
      .b(arr[1]),
      .val(val + 8'h40)
  );
  always @(posedge clk) begin
    `checkh(q, (val ^ (active() ? 8'h5a : 8'h0)) ^ 8'h01);
    `checkh(s, (val ^ (active() ? 8'h5a : 8'h0)) ^ 8'hff);
    `checkh(s1.data, (val + 8'h10) ^ (active() ? 8'h3c : 8'h0));
    `checkh(s2.data, val + 8'h20);
    `checkh(arr[0].data, (val + 8'h30) ^ (active() ? 8'h96 : 8'h0));
    `checkh(arr[1].data, val + 8'h40);
  end

  // Test: interfaces nested in an interface, as an instance (mn.ob.in.data) and as an array
  // element (mn.ob.arr[1].data, mn.ob.arr[0] not bound), and a signal of the outer interface
  // that reads a nested one (mn.ob.sum)
  logic [7:0] nq, nr, ns;
  mid_n mn (
      .val(val),
      .q(nq),
      .r(nr),
      .s(ns)
  );
  always @(posedge clk) begin
    `checkh(nq, val ^ (active() ? 8'h0f : 8'h0));
    `checkh(nr, (val ^ 8'h80) ^ (active() ? 8'hf0 : 8'h0));
    `checkh(ns, ((val ^ (active() ? 8'h0f : 8'h0)) + 8'h01) ^ (active() ? 8'h55 : 8'h0));
    `checkh(mn.ob.arr[0].data, val ^ 8'h40);
    `checkh(mn.ob.in.other, 8'h00);
  end
endmodule
