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

// Unique constraint on arrays that are not randomized by the class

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
  bit [3:0] q[$];
  bit [3:0] fixed[3];
  rand int x;
  constraint c {
    unique {q};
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
  bit [1:0] k[$];
  rand bit [1:0] q[$];
  constraint c {unique {q, k};}
endclass

class Frozen;
  rand bit [3:0] q[$];
  constraint c {unique {q};}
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

module t;
  int randomize_result;
  initial begin
    automatic PackageArray p = new;
    automatic OtherClassArray o = new;
    automatic NonRand n = new;
    automatic NonRandGuarded g = new;
    automatic NonRandAndRand a = new;
    automatic Frozen f = new;
    automatic SameNameOther so = new;
    automatic SameNamePackage sp = new;
    automatic HidesBase hb = new;
    automatic PackageArray2 p2 = new;
    automatic TwoPackages tp = new;
    Other::arr = '{3, 1, 0, 2};
    randomize_result = p.randomize();
    `checkd(randomize_result, 1);
    `checkd(p.x, 3);
    randomize_result = o.randomize();
    `checkd(randomize_result, 1);
    `checkd(o.x, 4);
    `checkd(Other::arr[0], 2'd3);
    `checkd(Other::arr[3], 2'd2);
    Other::arr[3] = 3;
    randomize_result = o.randomize();
    `checkd(randomize_result, 0);

    n.q = '{5, 6, 7};
    n.fixed = '{1, 2, 3};
    repeat (5) begin
      randomize_result = n.randomize();
      `checkd(randomize_result, 1);
      `checkd(n.x, 5);
      for (int i = 0; i < 3; ++i) begin
        `checkd(n.q[i], 4'(i + 5));
        `checkd(n.fixed[i], 4'(i + 1));
      end
    end
    n.q = '{5, 5};
    randomize_result = n.randomize();
    `checkd(randomize_result, 0);
    n.q = '{5, 6};
    n.fixed[1] = 1;
    randomize_result = n.randomize();
    `checkd(randomize_result, 0);

    g.fixed = '{1, 1, 3};
    repeat (5) begin
      randomize_result = g.randomize();
      `checkd(randomize_result, 1);
      `checkd(g.sel, 0);
      `checkd(g.fixed[1], 4'd1);
    end

    a.k = '{0, 1};
    a.q = '{0, 0};
    repeat (5) begin
      randomize_result = a.randomize();
      `checkd(randomize_result, 1);
      `checkd(a.k[0], 2'd0);
      `checkd(a.k[1], 2'd1);
      `checkd(a.q[0] + a.q[1], 2'd1);  // 2 and 3
      `checkd(a.q[0][1] & a.q[1][1], 1'b1);
    end

    f.q = '{5, 5};
    f.q.rand_mode(0);
    randomize_result = f.randomize();
    `checkd(randomize_result, 0);
    f.q[1] = 6;
    randomize_result = f.randomize();
    `checkd(randomize_result, 1);
    `checkd(f.q[0], 4'd5);
    `checkd(f.q[1], 4'd6);

    randomize_result = p2.randomize();
    `checkd(randomize_result, 1);
    `checkd(p2.x, 6);
    pkg::arr[3] = 0;
    randomize_result = p.randomize();
    `checkd(randomize_result, 0);
    randomize_result = p2.randomize();
    `checkd(randomize_result, 0);
    pkg::arr[3] = 3;

    pa::Same::arr = '{1, 2};
    pb::Same::arr = '{3, 4};
    randomize_result = tp.randomize();
    `checkd(randomize_result, 1);
    `checkd(tp.x, 7);
    pb::Same::arr[1] = 1;
    randomize_result = tp.randomize();
    `checkd(randomize_result, 0);

    Other::arr = '{3, 1, 0, 2};
    so.arr = '{0, 0};
    sp.arr = '{0, 0};
    hb.arr = '{0, 0};
    repeat (5) begin
      randomize_result = so.randomize();
      `checkd(randomize_result, 1);
      `check_range(so.arr[0], 10, 15);
      `check_range(so.arr[1], 10, 15);
      `checkd(Other::arr[1], 2'd1);
      randomize_result = sp.randomize();
      `checkd(randomize_result, 1);
      `check_range(sp.arr[0], 10, 15);
      `check_range(sp.arr[1], 10, 15);
      randomize_result = hb.randomize();
      `checkd(randomize_result, 1);
      `check_range(hb.arr[0], 10, 15);
      `check_range(hb.arr[1], 10, 15);
      `checkd(hb.base_unchanged(), 1'b1);
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
