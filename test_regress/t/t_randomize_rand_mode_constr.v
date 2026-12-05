// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2024 Antmicro
// SPDX-License-Identifier: CC0-1.0

class Foo;
  rand int a;
  rand int b;
endclass

class Bar;
  rand int x;
  rand Foo foo;

  constraint x_gt_0 {x > 0;}
  ;

  function new;
    foo = new;
  endfunction
endclass

class Qux extends Bar;
  rand int y;
  constraint y_gt_x {y > x;}
  ;
  constraint y_lt_10 {y < 10;}
  ;

  function bit get_rand_mode();
    return bit'(y.rand_mode());
  endfunction

  function void test;
    logic ok = 0;
    x.rand_mode(1);
    if (x.rand_mode != 1) $stop;  // Note no rand_mode parens
    if (get_rand_mode() != 1) $stop;
    y.rand_mode(0);
    if (y.rand_mode() != 0) $stop;  // Note has rand_mode parens

    foo.a.rand_mode(0);
    if (foo.a.rand_mode != 0) $stop;  // Note no rand_mode parens
    foo.b.rand_mode(1);
    if (foo.b.rand_mode() != 1) $stop;  // Note has rand_mode parens

    for (int i = 0; i < 20; ++i) begin
      x = 4;
      y = 8;
      foo.a = 15;
      foo.b = 16;
      void'(randomize());
      if (x >= y) $stop;
      if (x != 4) ok = 1;
      if (y != 8) $stop;
      if (foo.a != 15) $stop;
      if (foo.b != 16) ok = 1;
    end
    if (!ok) $stop;
    foo.b = 16;
    foo.rand_mode(0);
    if (foo.rand_mode == 1) $stop;
    if (foo.a.rand_mode == 1) $stop;
    if (foo.b.rand_mode == 0) $stop;
    void'(randomize());
    if (foo.a != 15) $stop;
    if (foo.b != 16) $stop;
    ok = 0;
    foo.rand_mode(1);
    if (foo.rand_mode == 0) $stop;
    for (int i = 0; i < 20; ++i) begin
      foo.a = 23;
      foo.b = 42;
      void'(randomize());
      if (foo.a != 23) $stop;
      if (foo.b != 42) ok = 1;
    end
    if (!ok) $stop;
  endfunction
endclass

class Baz;
  Qux qux;

  function new();
    qux = new;
  endfunction

  function void test;
    qux.x = 42;
    qux.rand_mode(0);
    if (qux.x.rand_mode == 1) $stop;
    void'(qux.randomize());
    if (qux.x != 42) $stop;
  endfunction
endclass

class Quux;
  rand int x;
endclass

typedef struct {rand bit [6:0] f;} field_t;

class FieldArray;
  rand field_t fa[3:1];
endclass

class FieldArrayOwner;
  rand FieldArray h = new;
  rand bit [6:0] y;
  constraint c {y == h.fa[2].f;}
endclass

class SubLeaf;
  rand bit [6:0] f;
  function void setmode(bit on);
    f.rand_mode(on);
  endfunction
endclass

class SubMid;
  rand SubLeaf l = new;
endclass

// Members of sub-objects that randomize() arguments or a handle's rand_mode leave out
class SubOwner;
  static rand SubLeaf sh = new;
  rand bit [6:0] w;
  constraint c_static {w == sh.f;}
  rand SubLeaf h = new;
  rand SubMid m = new;
  rand bit [6:0] y;
  rand bit [6:0] z;
  constraint c {
    y == h.f;
    z == m.l.f;
  }
endclass

module t;
  initial begin
    automatic logic ok = 0;
    automatic int res;
    automatic Baz baz = new;
    automatic Qux qux = new;
    automatic Quux quux = new;

    baz.test;
    qux.test;

    qux.x.rand_mode(0);
    if (qux.x.rand_mode == 1) $stop;
    qux.y.rand_mode(1);
    if (qux.y.rand_mode == 0) $stop;
    qux.foo.a.rand_mode(1);
    if (qux.foo.a.rand_mode == 0) $stop;
    qux.foo.b.rand_mode(0);
    if (qux.foo.b.rand_mode == 1) $stop;
    for (int i = 0; i < 20; ++i) begin
      qux.x = 5;
      qux.y = 8;
      qux.foo.a = 13;
      qux.foo.b = 21;
      res = qux.randomize() with {y > 5;};
      if (qux.x >= qux.y) $stop;
      if (qux.y <= 5) $stop;
      if (qux.x != 5) $stop;
      if (qux.y != 8) ok = 1;
      if (qux.foo.a != 13) ok = 1;
      if (qux.foo.b != 21) $stop;
    end
    if (!ok) $stop;

    quux.x.rand_mode(0);
    quux.x = 1000;
    res = quux.randomize() with {x != 1000;};
    if (quux.x != 1000) $stop;
    quux.rand_mode(1);
    res = quux.randomize() with {x != 1000;};
    if (quux.x == 1000) $stop;

    begin
      // A sub-object's struct array with rand_mode off keeps its fields
      automatic FieldArrayOwner owner = new;
      owner.h.fa[2].f = 45;
      owner.h.fa.rand_mode(0);
      for (int i = 0; i < 5; ++i) begin
        if (owner.randomize() != 1) $stop;
        if (owner.y != 45) $stop;
        if (owner.h.fa[2].f != 45) $stop;
      end
      ok = 0;
      owner.h.fa.rand_mode(1);
      for (int i = 0; i < 20; ++i) begin
        if (owner.randomize() != 1) $stop;
        if (owner.y != owner.h.fa[2].f) $stop;
        if (owner.h.fa[2].f != 45) ok = 1;
      end
      if (!ok) $stop;
    end

    begin
      automatic SubOwner so = new;
      automatic bit changed = 0;
      so.h.f = 7'd40;
      so.m.l.f = 7'd50;
      repeat (3) begin
        if (so.randomize(y, z) != 1) $stop;
        if (so.y != 40 || so.h.f != 40 || so.z != 50 || so.m.l.f != 50) $stop;
      end
      so.h.rand_mode(0);
      so.m.rand_mode(0);
      if (so.randomize() != 1) $stop;
      if (so.y != 40 || so.h.f != 40 || so.z != 50 || so.m.l.f != 50) $stop;
      if (so.w != SubOwner::sh.f) $stop;
      so.m.rand_mode(1);
      so.m.l.rand_mode(0);
      if (so.randomize() != 1) $stop;
      if (so.y != 40 || so.h.f != 40 || so.z != 50 || so.m.l.f != 50) $stop;
      so.h.rand_mode(1);
      so.m.l.rand_mode(1);
      so.h.setmode(1);
      for (int i = 0; i < 20; ++i) begin
        if (so.randomize(h, m, y, z) != 1) $stop;
        if (so.y != so.h.f || so.z != so.m.l.f) $stop;
        if (so.h.f != 40 && so.m.l.f != 50) changed = 1;
      end
      if (!changed) $stop;
    end

    qux.x = 1024;
    qux.y = 512;
    qux.rand_mode(0);
    if (qux.randomize() == 1) $stop;

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
