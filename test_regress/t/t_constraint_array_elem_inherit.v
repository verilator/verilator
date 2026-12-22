// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Chad Quickstad
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define check_range(gotv,minv,maxv) do if ((gotv) < (minv) || (gotv) > (maxv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d-%0d\n", `__FILE__,`__LINE__, (gotv), (minv), (maxv)); `stop; end while(0);
// verilog_format: on

// Constrained arrays of a base class, with elements added after new()

typedef struct {rand bit [7:0] f;} struct_t;

// Constraints in derived classes
class Base;
  rand int unsigned m[int];
  rand struct_t s[int];
  rand bit [1:0] u[$];
  rand int unsigned w[$];
  function new();
    m[1] = 0;
    s[1].f = 0;
  endfunction
endclass

class DerivedA extends Base;
  constraint c {
    foreach (m[i]) m[i] inside {[10 : 13]};
    foreach (s[i]) s[i].f inside {[10 : 13]};
    unique {u};
    w.sum() == 50;
  }
endclass

class DerivedB extends Base;
  constraint c {
    foreach (m[i]) m[i] inside {[20 : 23]};
    foreach (s[i]) s[i].f inside {[20 : 23]};
    unique {u};
    w.sum() == 60;
  }
endclass

class NoArray;
  rand int k;
  constraint c_k {k == 5;}
endclass

class AddsArray extends NoArray;
  rand struct_t s[$];
  constraint c_s {foreach (s[i]) s[i].f inside {[10 : 13]};}
endclass

class AddsPlainArrays extends NoArray;
  rand bit [99:0] q[$];
  rand bit [4:0] m[string];
  constraint c_q {foreach (q[i]) q[i] < 9;}
  constraint c_m {foreach (m[i]) m[i] < 9;}
endclass

class AddsSize extends NoArray;
  rand bit [7:0] q[$];
  rand bit [7:0] d[];  // Only size constrained
  constraint c_q {
    q.size() == 2;
    foreach (q[i]) q[i] < 9;
  }
  constraint c_d {d.size() == 3;}
endclass

// Arrays with the same name in a base and derived class
class SameNameBase;
  rand bit [7:0] q[$];
  constraint c_base {foreach (q[i]) q[i] != 5;}
endclass

class SameNameDerived extends SameNameBase;
  rand bit [7:0] q[$];
  constraint c {foreach (q[i]) q[i] > 100;}
endclass

class Unconstrained extends Base;
  rand int x;
  constraint c {x == 1;}
endclass

// Constraints in a base class that is not itself randomized
class CBase;
  rand int unsigned m[int];
  constraint c {foreach (m[i]) m[i] inside {[10 : 13]};}
endclass

class CDerivedA extends CBase;
endclass

class CDerivedB extends CBase;
  rand int x;
  rand int y;
  constraint d {x == 1;}
endclass

class CDerivedB2 extends CDerivedB;
  constraint e {foreach (m[i]) m[i] != 11;}
endclass

module t;
  int randomize_result;

  task automatic check(Base o, int lo, int sum);
    o.m[2] = 0;
    o.s[2].f = 0;
    repeat (4) o.u.push_back(0);
    repeat (3) o.w.push_back(0);
    repeat (2) begin
      randomize_result = o.randomize();
      `checkd(randomize_result, 1);
      foreach (o.m[i]) `check_range(o.m[i], lo, lo + 3);
      foreach (o.s[i]) `check_range(32'(o.s[i].f), lo, lo + 3);
      foreach (o.u[i]) foreach (o.u[j]) if (i != j) `checkd(o.u[i] == o.u[j], 0);
      `checkd(o.w[0] + o.w[1] + o.w[2], sum);
    end
  endtask

  task automatic check_c(CBase o);
    o.m[2] = 0;
    repeat (2) begin
      randomize_result = o.randomize();
      `checkd(randomize_result, 1);
      `check_range(o.m[2], 10, 13);
    end
  endtask

  // Inline constraints that do not use the array
  task automatic check_with(CDerivedB o);
    for (int i = 3; i < 5; ++i) begin
      o.m[i] = 0;
      randomize_result = o.randomize() with {y == 7;};
      `checkd(randomize_result, 1);
      foreach (o.m[j]) `check_range(o.m[j], 10, 13);
      `checkd(o.y, 7);
    end
  endtask

  initial begin
    automatic Base base = new;
    automatic DerivedA a = new;
    automatic DerivedB b = new;
    automatic Unconstrained un = new;
    automatic AddsArray aa = new;
    automatic NoArray na = aa;
    automatic AddsPlainArrays ap = new;
    automatic AddsSize as = new;
    automatic SameNameDerived sn = new;
    automatic bit changed_m;
    automatic bit changed_s;
    automatic CDerivedA ca = new;
    automatic CDerivedB cb = new;
    automatic CDerivedB2 cb2 = new;

    randomize_result = base.randomize();
    `checkd(randomize_result, 1);
    check(a, 10, 50);
    check(b, 20, 60);
    check_c(ca);
    check_c(cb);
    `checkd(cb.x, 1);
    check_c(cb2);
    `checkd(cb2.x, 1);
    `checkd(cb2.m[2] == 11, 0);
    check_with(cb);

    // Inline constraints, on a handle of a base class without the constraints
    base = a;
    a.m[3] = 0;
    a.s[3].f = 0;
    randomize_result = base.randomize() with {m[1] != 10;};
    `checkd(randomize_result, 1);
    `check_range(a.m[1], 11, 13);
    `check_range(a.m[3], 10, 13);
    `check_range(32'(a.s[3].f), 10, 13);

    // Checking only, on a handle of a base class without the array
    aa.k = 5;
    aa.s.push_back('{f: 11});
    randomize_result = na.randomize(null);
    `checkd(randomize_result, 1);
    aa.s[0].f = 99;
    randomize_result = na.randomize(null);
    `checkd(randomize_result, 0);
    randomize_result = na.randomize();
    `checkd(randomize_result, 1);
    `check_range(aa.s[0].f, 10, 13);

    na = ap;
    ap.k = 5;
    randomize_result = na.randomize(null);
    `checkd(randomize_result, 1);
    ap.q = '{3, 4};
    ap.m["a"] = 5;
    randomize_result = na.randomize(null);
    `checkd(randomize_result, 1);
    `checkd(ap.q[1], 100'd4);
    ap.q[1] = 100'd1 << 80;
    randomize_result = na.randomize(null);
    `checkd(randomize_result, 0);
    ap.q[1] = 4;
    ap.m["a"] = 20;
    randomize_result = na.randomize(null);
    `checkd(randomize_result, 0);

    na = as;
    as.k = 5;
    as.q = '{3, 4};
    as.d = new[3];
    randomize_result = na.randomize(null);
    `checkd(randomize_result, 1);
    randomize_result = na.randomize();
    `checkd(randomize_result, 1);
    as.q.push_back(1);
    randomize_result = na.randomize(null);
    `checkd(randomize_result, 0);
    `checkd(as.q.size(), 3);
    as.q.delete();
    randomize_result = na.randomize(null);
    `checkd(randomize_result, 0);
    as.q = '{3, 4};
    as.d = new[4];
    randomize_result = na.randomize(null);
    `checkd(randomize_result, 0);
    as.d = new[3];
    randomize_result = na.randomize(null);
    `checkd(randomize_result, 1);

    sn.q = '{0, 0, 0};
    repeat (5) begin
      randomize_result = sn.randomize();
      `checkd(randomize_result, 1);
      foreach (sn.q[i]) `check_range(sn.q[i], 101, 255);
      sn.q.push_back(0);
    end

    // Arrays constrained only in other classes are still randomized
    un.m[2] = 0;
    un.s[2].f = 0;
    repeat (20) begin
      randomize_result = un.randomize();
      `checkd(randomize_result, 1);
      changed_m |= un.m[2] != 0;
      changed_s |= un.s[2].f != 0;
    end
    `checkd(changed_m, 1);
    `checkd(changed_s, 1);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
