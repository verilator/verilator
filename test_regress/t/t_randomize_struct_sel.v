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

class StructChild;
  rand rand_inner_t s;
  function void freeze();
    this.rand_mode(0);
  endfunction
endclass

// A field of a sub-object's struct whose rand_mode is off.
class GatedChildField;
  rand StructChild h = new;
  rand bit [14:0] y;
  constraint c {y == h.s.f;}
endclass

class GatedStaticField;
  static rand rand_inner_t s;
  rand bit [14:0] y;
  constraint c {y == s.f;}
endclass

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

// A ternary on a dynamic array element next to a gated member
class GatedCondField;
  rand tag_t s;
  rand bit [6:0] y;
  bit flags[];
  bit nested[][];
  constraint c {y == (flags[0] ? s.tag : (nested[0][0] ? 7'd5 : 7'd6));}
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

// Member arrays of elements of struct arrays whose rand_mode is on.
class EnabledStructArray;
  rand arr_field_t s[2];
  rand arr_field_t q[$];
  rand arr_field_t d[];
  rand bit [1:0] i;
  rand bit [6:0] y;
  constraint c {
    y == s[0].arr[i];
    s[0].arr[0] == 7'd11;
    s[0].arr[1] == 7'd22;
    s[0].arr[2] == 7'd33;
    s[1].arr == s[0].arr;
    q[0].arr[i] == y;
    d[0].arr == q[0].arr;
  }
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
    `checkd(g.r.in.f, 15'h31);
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

  initial begin
    automatic EnabledStructArray g = new;
    automatic int ok;
    g.q.push_back('{default: 0});
    g.d = new[1];
    g.s.rand_mode(1);
    g.q.rand_mode(1);
    g.d.rand_mode(1);
    for (int j = 0; j < 3; j++) begin
      ok = g.randomize() with {i == 2'(j);};
      `checkd(ok, 1);
      `checkd(g.y, 7'(11 * (j + 1)));
      `checkd(g.s[1].arr[j], g.y);
      `checkd(g.q[0].arr[j], g.y);
      `checkd(g.d[0].arr[j], g.y);
    end
  end

  initial begin
    automatic GatedChildField g = new;
    automatic int ok;
    automatic int changed = 0;
    g.h.s.f = 15'h1234;
    g.h.s.rand_mode(0);
    repeat (3) begin
      ok = g.randomize();
      `checkd(ok, 1);
      `checkd(g.y, 15'h1234);
      `checkd(g.h.s.f, 15'h1234);
    end
    g.h.s.rand_mode(1);
    repeat (8) begin
      ok = g.randomize();
      `checkd(ok, 1);
      `checkd(g.y, g.h.s.f);
      if (g.h.s.f != 15'h1234) changed = 1;
    end
    `checkd(changed, 1);
    g.h.s.f = 15'h0567;
    g.h.freeze();
    ok = g.randomize();
    `checkd(ok, 1);
    `checkd(g.y, 15'h0567);
    `checkd(g.h.s.f, 15'h0567);
  end

  initial begin
    automatic GatedStaticField g = new;
    automatic int ok;
    ok = g.randomize();
    `checkd(ok, 1);
    `checkd(g.y, g.s.f);
    g.s.rand_mode(0);
    g.s.f = 15'h0b33;
    repeat (3) begin
      ok = g.randomize();
      `checkd(ok, 1);
      `checkd(g.y, 15'h0b33);
      `checkd(g.s.f, 15'h0b33);
    end
  end

  initial begin
    automatic GatedCondField gc = new;
    automatic int ok;
    gc.flags = new[1];
    gc.nested = new[1];
    gc.nested[0] = new[1];
    gc.s.tag = 7'd9;
    gc.s.rand_mode(0);
    gc.flags[0] = 1'b1;
    ok = gc.randomize();
    `checkd(ok, 1);
    `checkd(gc.y, 7'd9);
    gc.flags[0] = 1'b0;
    gc.nested[0][0] = 1'b1;
    ok = gc.randomize();
    `checkd(ok, 1);
    `checkd(gc.y, 7'd5);
    `checkd(gc.s.tag, 7'd9);
  end

  ConstrClass o;
  initial begin
    automatic int ok;
    o = new;
    o.obj.x = 42;
    ok = o.randomize();
    `checkd(ok, 1);
    `checkd(o.rand_int, o.obj.x);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
