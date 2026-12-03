// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

typedef struct {int x;} struct_t;

typedef struct {bit [6:0] tag;} tag_t;

typedef struct {tag_t inner;} mid_t;

typedef struct {rand bit [14:0] f;} rand_inner_t;

typedef struct {rand rand_inner_t in;} rand_outer_t;

typedef struct {rand bit [6:0] arr[3];} arr_field_t;

class ConstrClass;
  struct_t obj;
  rand int rand_int;
  constraint addr_c {rand_int == obj.x;}
endclass

// A field of a struct gated by randomize(args) or rand_mode(0).
class GatedField;
  rand tag_t s;
  rand int n;
  constraint c {s.tag == 7'h5;}
endclass

class GatedNestedField;
  rand mid_t m;
  rand int n;
  constraint c {m.inner.tag == 7'h5;}
endclass

class GatedRandNestedField;
  rand rand_outer_t r;
  rand bit [14:0] y;
  constraint c {y == r.in.f;}
endclass

class GatedArrayElementField;
  rand tag_t arr[3];
  rand int n;
  constraint c {arr[1].tag == 7'h5;}
endclass

class GatedMemberArray;
  rand arr_field_t s;
  rand bit [6:0] y;
  constraint c {y == s.arr[1];}
endclass

module t;

  initial begin
    automatic GatedField g = new;
    automatic int ok;
    g.s.tag = 7'h5;
    ok = g.randomize(n);
    `checkd(ok, 1);
    `checkd(g.s.tag, 7'h5);
    g.s.tag = 7'h0;
    ok = g.randomize(s, n);
    `checkd(ok, 1);
    `checkd(g.s.tag, 7'h5);
    g.s.tag = 7'h3;
    g.s.rand_mode(0);
    ok = g.randomize();
    `checkd(ok, 0);
    `checkd(g.s.tag, 7'h3);
    g.s.rand_mode(1);
    ok = g.randomize();
    `checkd(ok, 1);
    `checkd(g.s.tag, 7'h5);
  end

  initial begin
    automatic GatedNestedField g = new;
    automatic int ok;
    g.m.inner.tag = 7'h5;
    ok = g.randomize(n);
    `checkd(ok, 1);
    `checkd(g.m.inner.tag, 7'h5);
    g.m.inner.tag = 7'h0;
    ok = g.randomize(m, n);
    `checkd(ok, 1);
    `checkd(g.m.inner.tag, 7'h5);
  end

  initial begin
    automatic GatedRandNestedField g = new;
    automatic int ok;
    g.r.in.f = 15'h31;
    ok = g.randomize(y);
    `checkd(ok, 1);
    `checkd(g.y, 15'h31);
    `checkd(g.r.in.f, 15'h31);
    g.r.rand_mode(0);
    ok = g.randomize();
    `checkd(ok, 1);
    `checkd(g.y, 15'h31);
  end

  initial begin
    automatic GatedArrayElementField g = new;
    automatic int ok;
    g.arr[1].tag = 7'h5;
    ok = g.randomize(n);
    `checkd(ok, 1);
    `checkd(g.arr[1].tag, 7'h5);
    g.arr[1].tag = 7'h0;
    g.arr.rand_mode(0);
    ok = g.randomize();
    `checkd(ok, 0);
    g.arr.rand_mode(1);
    ok = g.randomize();
    `checkd(ok, 1);
    `checkd(g.arr[1].tag, 7'h5);
  end

  initial begin
    automatic GatedMemberArray g = new;
    automatic int ok;
    g.s.arr[1] = 7'h2b;
    ok = g.randomize(y);
    `checkd(ok, 1);
    `checkd(g.y, 7'h2b);
    `checkd(g.s.arr[1], 7'h2b);
    g.s.rand_mode(0);
    g.s.arr[1] = 7'h15;
    ok = g.randomize();
    `checkd(ok, 1);
    `checkd(g.y, 7'h15);
  end

  ConstrClass o;
  initial begin
    o = new;
    o.obj.x = 42;
    if (o.randomize() == 0) begin
      $display("Randomization failed");
      $stop;
    end
    else if (o.obj.x != o.rand_int) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
