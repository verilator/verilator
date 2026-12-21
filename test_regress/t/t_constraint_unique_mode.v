// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 BRDR LIFE
// SPDX-License-Identifier: CC0-1.0

// A 'unique' constraint takes part in constraint_mode(), and a 'unique' over a
// typedef'd array resolves through the typedef. Arrays in a 'unique' that the
// class does not randomize, or with rand_mode(0), keep their values.

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
`define check_range(gotv,minv,maxv) do if ((gotv) < (minv) || (gotv) > (maxv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d-%0d\n", `__FILE__,`__LINE__, (gotv), (minv), (maxv)); `stop; end while(0)
// verilog_format: on

typedef bit [1:0] arr_t[4];

class C;
  rand arr_t arr;

  constraint uniq {unique {arr};}
endclass

package pkg;
  bit [1:0] arr[4] = '{0, 1, 2, 3};
endpackage

package pa;
  class Same;
    static bit [3:0] arr[2];
  endclass
endpackage

package pb;
  class Same;
    static bit [3:0] arr[2];
  endclass
endpackage

class Other;
  static rand bit [1:0] arr[4];
endclass

class PackageArray;
  rand int x;
  constraint c {
    unique {pkg::arr};
    x == 3;
  }
endclass

// A second class with the same constraint
class PackageArray2;
  rand int x;
  constraint c {
    unique {pkg::arr};
    x == 6;
  }
endclass

// Classes with the same name in different packages
class TwoPackages;
  rand int x;
  constraint c {
    unique {pa::Same::arr, pb::Same::arr};
    x == 7;
  }
endclass

class OtherClassArray;
  rand int x;
  constraint c {
    unique {Other::arr};
    x == 4;
  }
endclass

class NonRand;
  bit [3:0] fixed[3];
  rand int x;
  constraint c {
    unique {fixed};
    x == 5;
  }
endclass

class NonRandGuarded;
  bit [3:0] fixed[3];
  rand bit sel;
  constraint c {
    if (sel) {
      unique {fixed};
    }
  }
endclass

class NonRandAndRand;
  bit [1:0] k[2];
  rand bit [1:0] r[2];
  constraint c {unique {r, k};}
endclass

class Frozen;
  rand bit [3:0] r[2];
  constraint c {unique {r};}
endclass

// Arrays with the name of a random array of this class
class SameNameOther;
  rand bit [3:0] arr[$];
  constraint c {
    unique {Other::arr};
    foreach (arr[i]) arr[i] > 9;
  }
endclass

class SameNamePackage;
  rand bit [3:0] arr[$];
  constraint c {
    unique {pkg::arr};
    foreach (arr[i]) arr[i] > 9;
  }
endclass

class HiddenBase;
  bit [3:0] arr[3] = '{1, 2, 3};
  constraint c_base {unique {arr};}
  function bit base_unchanged();
    return arr[0] == 1 && arr[1] == 2 && arr[2] == 3;
  endfunction
endclass

class HidesBase extends HiddenBase;
  rand bit [3:0] arr[$];
  constraint c {foreach (arr[i]) arr[i] > 9;}
endclass

// Arrays whose elements move or are deleted after new()
class FrozenResized;
  rand bit [3:0] q[$];
  rand bit [3:0] d[];
  constraint c {
    unique {q};
    unique {d};
  }
  function new();
    q = '{1, 2, 1};
    d = '{1, 2, 1, 2};
  endfunction
endclass

class NonRandResized;
  bit [3:0] q[$];
  rand int x;
  constraint c {
    unique {q};
    x == 8;
  }
  function new();
    q = '{1, 2, 1};
  endfunction
endclass

// Static random array of another class, reached through a random handle
class StaticRand;
  static rand bit [3:0] arr[3];
endclass

class HandleStatic1;
  rand StaticRand o = new;
  constraint c {unique {o.arr};}
endclass

class HandleStatic2;
  rand bit [3:0] w[3];  // Has the rand_mode index of the static array in its class
  rand StaticRand o = new;
  constraint c {
    unique {w};
    unique {o.arr};
  }
endclass

// Static and non-static arrays have separate rand_modes
class OwnStatic;
  static rand bit [3:0] v[3];
  rand bit [3:0] w[3];
  constraint c {
    unique {v};
    unique {w};
  }
endclass

module t;
  initial begin
    automatic C c = new;
    automatic PackageArray p = new;
    automatic PackageArray2 p2 = new;
    automatic TwoPackages tp = new;
    automatic OtherClassArray o = new;
    automatic NonRand n = new;
    automatic NonRandGuarded g = new;
    automatic NonRandAndRand a = new;
    automatic Frozen f = new;
    automatic SameNameOther so = new;
    automatic SameNamePackage sp = new;
    automatic HidesBase hb = new;
    automatic FrozenResized fr = new;
    automatic NonRandResized nr = new;
    automatic HandleStatic1 h1 = new;
    automatic HandleStatic2 h2 = new;
    automatic OwnStatic os = new;
    int ok;

    // Four distinct 2-bit values are a permutation of 0..3
    for (int i = 0; i < 10; ++i) begin
      ok = c.randomize();
      `checkd(ok, 1);
      foreach (c.arr[j]) foreach (c.arr[k]) if (j != k) `checkh(c.arr[j] == c.arr[k], 1'b0);
    end
    ok = c.randomize() with {arr[0] == arr[1];};
    `checkd(ok, 0);

    // Disabled, the array is unconstrained
    c.uniq.constraint_mode(0);
    ok = c.randomize() with {arr[0] == arr[1];};
    `checkd(ok, 1);

    // Enabled again, distinctness is back
    c.uniq.constraint_mode(1);
    ok = c.randomize() with {arr[0] == arr[1];};
    `checkd(ok, 0);
    for (int i = 0; i < 10; ++i) begin
      ok = c.randomize();
      `checkd(ok, 1);
      foreach (c.arr[j]) foreach (c.arr[k]) if (j != k) `checkh(c.arr[j] == c.arr[k], 1'b0);
    end

    // Arrays not randomized by the class are constant
    ok = p.randomize();
    `checkd(ok, 1);
    `checkd(p.x, 3);
    ok = p2.randomize();
    `checkd(ok, 1);
    `checkd(p2.x, 6);
    pkg::arr[3] = 0;
    ok = p.randomize();
    `checkd(ok, 0);
    ok = p2.randomize();
    `checkd(ok, 0);
    pkg::arr[3] = 3;

    pa::Same::arr = '{1, 2};
    pb::Same::arr = '{3, 4};
    ok = tp.randomize();
    `checkd(ok, 1);
    `checkd(tp.x, 7);
    pb::Same::arr[1] = 1;
    ok = tp.randomize();
    `checkd(ok, 0);

    Other::arr = '{3, 1, 0, 2};
    ok = o.randomize();
    `checkd(ok, 1);
    `checkd(o.x, 4);
    `checkd(Other::arr[0], 2'd3);
    `checkd(Other::arr[3], 2'd2);
    Other::arr[3] = 3;
    ok = o.randomize();
    `checkd(ok, 0);

    n.fixed = '{1, 2, 3};
    repeat (5) begin
      ok = n.randomize();
      `checkd(ok, 1);
      `checkd(n.x, 5);
      for (int i = 0; i < 3; ++i) `checkd(n.fixed[i], 4'(i + 1));
    end
    n.fixed[1] = 1;
    ok = n.randomize();
    `checkd(ok, 0);

    g.fixed = '{1, 1, 3};
    repeat (5) begin
      ok = g.randomize();
      `checkd(ok, 1);
      `checkd(g.sel, 0);
      `checkd(g.fixed[1], 4'd1);
    end

    a.k = '{0, 1};
    repeat (5) begin
      ok = a.randomize();
      `checkd(ok, 1);
      `checkd(a.k[0], 2'd0);
      `checkd(a.k[1], 2'd1);
      `checkd(a.r[0] + a.r[1], 2'd1);  // 2 and 3
      `checkd(a.r[0][1] & a.r[1][1], 1'b1);
    end

    // rand_mode(0) arrays are constant
    f.r = '{5, 5};
    f.r.rand_mode(0);
    ok = f.randomize();
    `checkd(ok, 0);
    f.r[1] = 6;
    ok = f.randomize();
    `checkd(ok, 1);
    `checkd(f.r[0], 4'd5);
    `checkd(f.r[1], 4'd6);

    // Random arrays with the names of such arrays are randomized
    Other::arr = '{3, 1, 0, 2};
    so.arr = '{0, 0};
    sp.arr = '{0, 0};
    hb.arr = '{0, 0};
    repeat (5) begin
      ok = so.randomize();
      `checkd(ok, 1);
      `check_range(so.arr[0], 10, 15);
      `check_range(so.arr[1], 10, 15);
      `checkd(Other::arr[1], 2'd1);
      ok = sp.randomize();
      `checkd(ok, 1);
      `check_range(sp.arr[0], 10, 15);
      `check_range(sp.arr[1], 10, 15);
      ok = hb.randomize();
      `checkd(ok, 1);
      `check_range(hb.arr[0], 10, 15);
      `check_range(hb.arr[1], 10, 15);
      `checkd(hb.base_unchanged(), 1'b1);
    end

    // Elements as of new() are not used
    void'(fr.q.pop_back());
    fr.d = '{1, 2};
    fr.q.rand_mode(0);
    fr.d.rand_mode(0);
    ok = fr.randomize();
    `checkd(ok, 1);
    `checkd(fr.q.size(), 2);
    `checkd(fr.q[0], 4'd1);
    `checkd(fr.q[1], 4'd2);
    `checkd(fr.d.size(), 2);
    `checkd(fr.d[0], 4'd1);
    `checkd(fr.d[1], 4'd2);
    void'(nr.q.pop_back());
    ok = nr.randomize();
    `checkd(ok, 1);
    `checkd(nr.x, 8);

    // rand_mode of a static array of another class
    StaticRand::arr = '{1, 2, 3};
    h2.o.arr.rand_mode(0);
    repeat (5) begin
      ok = h1.randomize();
      `checkd(ok, 1);
      ok = h2.randomize();
      `checkd(ok, 1);
      ok = h2.randomize() with {w[0] == 5;};
      `checkd(ok, 1);
      `checkd(h2.w[0], 4'd5);
      for (int i = 0; i < 3; ++i) `checkd(StaticRand::arr[i], 4'(i + 1));
    end
    StaticRand::arr[1] = 1;
    ok = h1.randomize();
    `checkd(ok, 0);
    ok = h2.randomize();
    `checkd(ok, 0);
    h2.o.arr.rand_mode(1);
    h2.w = '{1, 2, 3};
    h2.w.rand_mode(0);
    ok = h1.randomize();
    `checkd(ok, 1);
    StaticRand::arr = '{1, 1, 1};
    ok = h2.randomize();
    `checkd(ok, 1);
    `checkh(StaticRand::arr[0] == StaticRand::arr[1], 1'b0);
    for (int i = 0; i < 3; ++i) `checkd(h2.w[i], 4'(i + 1));

    // rand_mode of a static array of this class
    OwnStatic::v = '{1, 1, 1};
    os.w = '{1, 2, 3};
    os.w.rand_mode(0);
    ok = os.randomize();
    `checkd(ok, 1);
    `checkh(OwnStatic::v[0] == OwnStatic::v[1], 1'b0);
    for (int i = 0; i < 3; ++i) `checkd(os.w[i], 4'(i + 1));
    os.w.rand_mode(1);
    os.v.rand_mode(0);
    OwnStatic::v = '{1, 2, 3};
    repeat (5) begin
      ok = os.randomize();
      `checkd(ok, 1);
      ok = os.randomize() with {w[0] == 5;};
      `checkd(ok, 1);
      for (int i = 0; i < 3; ++i) `checkd(OwnStatic::v[i], 4'(i + 1));
    end
    OwnStatic::v[1] = 1;
    ok = os.randomize();
    `checkd(ok, 0);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
