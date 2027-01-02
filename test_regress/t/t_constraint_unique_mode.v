// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 BRDR LIFE
// SPDX-License-Identifier: CC0-1.0

// A 'unique' constraint takes part in constraint_mode(), and a 'unique' over a
// typedef'd array resolves through the typedef. Fixed-size arrays in a 'unique'
// that the class does not randomize keep their values.

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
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

class NonRandAndRandGuarded;
  bit [1:0] k[2];
  rand bit [1:0] r[2];
  rand bit sel;
  constraint c {
    if (sel) {
      unique {r, k};
    }
  }
endclass

// The non-random array is ignored; elements are unique across the other arrays
class NonRandAndQueue;
  bit [2:0] k[2];
  rand bit [2:0] q[$];
  rand bit [2:0] r[4];
  constraint c_size {q.size() == 4;}
  /* verilator lint_off CONSTRAINTIGN */
  constraint c {unique {q, k, r};}
  /* verilator lint_on CONSTRAINTIGN */
endclass

// Elements are only compared with those of the same width
class WidthsGuarded;
  rand bit [1:0] r[4];
  rand bit [2:0] s[8];
  rand bit sel;
  /* verilator lint_off CONSTRAINTIGN */
  constraint c {
    if (sel) {
      unique {r, s};
    }
  }
  /* verilator lint_on CONSTRAINTIGN */
endclass

class WidthsNonRand;
  bit [7:0] k[2];
  bit [4:0] one[1];
  rand bit [1:0] r[4];
  rand bit [7:0] s[2];
  /* verilator lint_off CONSTRAINTIGN */
  constraint c {unique {k, one, r, s};}
  /* verilator lint_on CONSTRAINTIGN */
endclass

// Sibling classes constraining the same inherited arrays
class InheritedBase;
  bit [1:0] k[2];
  rand bit [1:0] r[2];
endclass

class Inherited1 extends InheritedBase;
  constraint c {unique {r, k};}
endclass

class Inherited2 extends InheritedBase;
  constraint c {unique {r, k};}
endclass

class InheritedDynBase;
  rand bit [1:0] d[];
endclass

class InheritedDyn1 extends InheritedDynBase;
  constraint c {unique {d};}
  function new;
    d = new[4];
  endfunction
endclass

class InheritedDyn2 extends InheritedDynBase;
  constraint c {unique {d};}
  function new;
    d = new[4];
  endfunction
endclass

// A 'unique' on an inherited array does not affect objects of the base class
class PlainBase;
  rand bit [31:0] r[8];
  rand bit [7:0] x;
  constraint c_base {x < 100;}
endclass

class PlainBaseUnique extends PlainBase;
  constraint c {unique {r};}
endclass

// nor subclasses whose own member has the name of the array
class OtherTypeBase;
  rand bit [1:0] r[2];
endclass

class OtherTypeUnique extends OtherTypeBase;
  constraint c {unique {r};}
endclass

class OtherTypeArray extends OtherTypeBase;
  rand bit [7:0] r[3];
  constraint c {r[0] > 100;}
endclass

class OtherTypeScalar extends OtherTypeBase;
  rand bit [7:0] r;
  constraint c {r > 100;}
endclass

class OtherTypeArrayUnique extends OtherTypeBase;
  rand bit [7:0] r[3];
  constraint c {unique {r};}
endclass

// Arrays that are only in the 'unique' of an inline constraint
class InlineBase;
  bit [1:0] k[2];
  rand bit [1:0] r[2];
endclass

class Inline1 extends InlineBase;
endclass

class Inline2 extends InlineBase;
  constraint c {r[0] != 3;}
endclass

// No random variables at all
class OnlyNonRand;
  bit [64:0] wide[1:3];
  bit [3:0] one[1];
  constraint c {
    unique {wide};
    unique {one};
  }
endclass

class NonRandAndUnrelated;
  bit [3:0] fixed[3];
  rand bit [1:0] x;
  constraint c {
    unique {fixed};
    x != 3;
  }
endclass

// Arrays with the name of a random array of this class, which need not be unique
class SameNameOther;
  rand bit [3:0] arr[$];
  constraint c {
    unique {Other::arr};
    foreach (arr[i]) arr[i] == 10;
  }
endclass

class SameNamePackage;
  rand bit [3:0] arr[$];
  constraint c {
    unique {pkg::arr};
    foreach (arr[i]) arr[i] == 10;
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
  constraint c {foreach (arr[i]) arr[i] == 10;}
endclass

// A random array with the name of a random array of the base class
class RandHiddenBase;
  rand bit [1:0] r[2];
  constraint c_base {unique {r};}
endclass

class RandHidesBase extends RandHiddenBase;
  rand bit [1:0] r[3];
  constraint c {unique {r};}
endclass

typedef struct {
  rand bit [3:0] a;
  rand bit [3:0] b;
} unpacked_t;

typedef struct packed {
  bit [3:0] a;
  bit [3:0] b;
} packed_t;

class RandStruct;
  rand unpacked_t s;
  constraint c {s.a != s.b;}
endclass

// A non-random array of unpacked structs keeps its values
class NonRandUnpacked;
  unpacked_t arr[2];
  rand bit [3:0] x;
  /* verilator lint_off CONSTRAINTIGN */
  constraint c {
    unique {arr};
    x == 3;
  }
  /* verilator lint_on CONSTRAINTIGN */
endclass

// A random array of unpacked structs is ignored, and still randomized
class RandUnpacked;
  unpacked_t k[2];
  rand unpacked_t r[2];
  rand bit [3:0] x;
  /* verilator lint_off CONSTRAINTIGN */
  constraint c {
    unique {r, k};
    x == 3;
  }
  /* verilator lint_on CONSTRAINTIGN */
endclass

class NonRandPacked;
  packed_t arr[2];
  rand bit [3:0] x;
  constraint c {
    unique {arr};
    x == 3;
  }
endclass

// Local arrays with the name of an array of the class
class LocalSameName;
  bit [3:0] arr[2];
  rand bit [3:0] x;
  constraint c {unique {arr};}
  function int wider(bit [7:0] a, bit [7:0] b);
    bit [7:0] arr[2];
    arr = '{a, b};
    return this.randomize() with {
      unique {local::arr};
      x == 3;
    };
  endfunction
  function int same_width(bit [3:0] a, bit [3:0] b);
    bit [3:0] arr[2];
    arr = '{a, b};
    return this.randomize() with {
      unique {local::arr};
      x == 4;
    };
  endfunction
endclass

// A local array and an array of a nested class with a keyword as its name
class LocalEscapedName;
  class \local ;
    static bit [3:0] arr[2];
  endclass
  rand bit [3:0] x;
  constraint c {unique {\local ::arr};}
  function void set_nested(bit [3:0] a, bit [3:0] b);
    \local ::arr = '{a, b};
  endfunction
  function int wider(bit [7:0] a, bit [7:0] b);
    bit [7:0] arr[2];
    arr = '{a, b};
    return this.randomize() with {
      unique {local::arr};
      x == 5;
    };
  endfunction
endclass

// Functions randomizing an object that does not hold the array
package pkg_func;
  class Plain;
    rand bit [3:0] x;
  endclass
  function automatic int local_scoped(Plain p, bit [3:0] a, bit [3:0] b);
    bit [3:0] arr[2] = '{a, b};
    int ok;
    ok = p.randomize() with {
      unique {local::arr};
      x == 8;
    };
    `checkd(arr[0], a);
    `checkd(arr[1], b);
    return ok;
  endfunction
  function automatic int local_plain(Plain p, bit [3:0] a, bit [3:0] b);
    bit [3:0] arr[2] = '{a, b};
    int ok;
    ok = p.randomize() with {
      unique {arr};
      x == 9;
    };
    `checkd(arr[0], a);
    `checkd(arr[1], b);
    return ok;
  endfunction
endpackage

module t;
  initial begin
    int ok;

    // Four distinct 2-bit values are a permutation of 0..3
    begin
      automatic C c = new;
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
    end

    // Arrays not randomized by the class are constant
    begin
      automatic PackageArray p = new;
      automatic PackageArray2 p2 = new;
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
    end

    begin
      automatic TwoPackages tp = new;
      pa::Same::arr = '{1, 2};
      pb::Same::arr = '{3, 4};
      ok = tp.randomize();
      `checkd(ok, 1);
      `checkd(tp.x, 7);
      pb::Same::arr[1] = 1;
      ok = tp.randomize();
      `checkd(ok, 0);
    end

    begin
      automatic OtherClassArray o = new;
      Other::arr = '{3, 1, 0, 2};
      ok = o.randomize();
      `checkd(ok, 1);
      `checkd(o.x, 4);
      `checkd(Other::arr[0], 2'd3);
      `checkd(Other::arr[3], 2'd2);
      Other::arr[3] = 3;
      ok = o.randomize();
      `checkd(ok, 0);
    end

    begin
      automatic NonRand n = new;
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
    end

    begin
      automatic NonRandGuarded g = new;
      g.fixed = '{1, 1, 3};
      repeat (5) begin
        ok = g.randomize();
        `checkd(ok, 1);
        `checkd(g.sel, 0);
        `checkd(g.fixed[1], 4'd1);
      end
    end

    begin
      automatic NonRandAndRand a = new;
      a.k = '{0, 1};
      repeat (5) begin
        ok = a.randomize();
        `checkd(ok, 1);
        `checkd(a.k[0], 2'd0);
        `checkd(a.k[1], 2'd1);
        `checkd(a.r[0] + a.r[1], 2'd1);  // 2 and 3
        `checkd(a.r[0][1] & a.r[1][1], 1'b1);
      end
    end

    // The random elements avoid the values the other array has at each call
    begin
      automatic NonRandAndRand a = new;
      for (int i = 0; i < 10; ++i) begin
        a.k = i[0] ? '{2, 3} : '{0, 1};
        ok = a.randomize();
        `checkd(ok, 1);
        `checkd(a.r[0][1], !i[0]);
        `checkd(a.r[1][1], !i[0]);
        `checkd(a.r[0] != a.r[1], 1'b1);
        `checkd(a.k[0], i[0] ? 2'd2 : 2'd0);
        `checkd(a.k[1], i[0] ? 2'd3 : 2'd1);
      end
      // No random values can make the group unique
      a.k = '{1, 1};
      ok = a.randomize();
      `checkd(ok, 0);
      `checkd(a.k[0], 2'd1);
      `checkd(a.k[1], 2'd1);
    end

    // Under a condition, elements are unique across all arrays of the group
    begin
      automatic NonRandAndRandGuarded g = new;
      g.k = '{0, 2};
      for (int i = 0; i < 10; ++i) begin
        ok = g.randomize() with {sel == 1;};
        `checkd(ok, 1);
        `checkd(g.r[0][0] & g.r[1][0], 1'b1);  // 1 and 3
        `checkd(g.r[0] != g.r[1], 1'b1);
      end
      ok = g.randomize() with {
        sel == 1;
        r[0] == 2;
      };
      `checkd(ok, 0);
      ok = g.randomize() with {
        sel == 0;
        r[0] == 2;
      };
      `checkd(ok, 1);
    end

    // Eight distinct 3-bit values are a permutation of 0..7
    begin
      automatic NonRandAndQueue m = new;
      bit [7:0] seen;
      m.k = '{1, 1};
      repeat (10) begin
        ok = m.randomize();
        `checkd(ok, 1);
        `checkd(m.q.size(), 4);
        seen = 0;
        foreach (m.q[i]) seen[m.q[i]] = 1;
        foreach (m.r[i]) seen[m.r[i]] = 1;
        `checkh(seen, 8'hff);
        `checkd(m.k[0], 3'd1);
        `checkd(m.k[1], 3'd1);
      end
      ok = m.randomize() with {q[0] == q[1];};
      `checkd(ok, 0);
    end

    // Elements are unique among those of the same width
    begin
      automatic WidthsGuarded w = new;
      automatic WidthsNonRand n = new;
      repeat (10) begin
        ok = w.randomize() with {sel == 1;};
        `checkd(ok, 1);
        foreach (w.r[i]) foreach (w.r[j]) if (i != j) `checkh(w.r[i] == w.r[j], 1'b0);
        foreach (w.s[i]) foreach (w.s[j]) if (i != j) `checkh(w.s[i] == w.s[j], 1'b0);
      end
      n.k = '{8'h02, 8'h34};
      n.one = '{5'h2};
      repeat (10) begin
        ok = n.randomize();
        `checkd(ok, 1);
        foreach (n.r[i]) foreach (n.r[j]) if (i != j) `checkh(n.r[i] == n.r[j], 1'b0);
        `checkh(n.k[0], 8'h02);
        `checkh(n.k[1], 8'h34);
        `checkh(n.one[0], 5'h2);
      end
      ok = n.randomize() with {s[0] == 8'h34;};
      `checkd(ok, 0);
      ok = n.randomize() with {s[0] == s[1];};
      `checkd(ok, 0);
    end

    // Each class constrains the inherited arrays
    begin
      automatic Inherited1 i1 = new;
      automatic Inherited2 i2 = new;
      automatic InheritedDyn1 d1 = new;
      automatic InheritedDyn2 d2 = new;
      i1.k = '{0, 1};
      i2.k = '{2, 3};
      repeat (5) begin
        ok = i1.randomize();
        `checkd(ok, 1);
        `checkd(i1.r[0] + i1.r[1], 2'd1);  // 2 and 3
        `checkd(i1.r[0][1] & i1.r[1][1], 1'b1);
        ok = i2.randomize();
        `checkd(ok, 1);
        `checkd(i2.r[0] + i2.r[1], 2'd1);  // 0 and 1
        `checkd(i2.r[0][1] | i2.r[1][1], 1'b0);
        ok = d1.randomize();
        `checkd(ok, 1);
        foreach (d1.d[i]) foreach (d1.d[j]) if (i != j) `checkh(d1.d[i] == d1.d[j], 1'b0);
        ok = d2.randomize();
        `checkd(ok, 1);
        foreach (d2.d[i]) foreach (d2.d[j]) if (i != j) `checkh(d2.d[i] == d2.d[j], 1'b0);
      end
    end

    // Randomizing a copy of a base class object keeps the original
    begin
      automatic PlainBaseUnique u = new;
      automatic PlainBase orig = new;
      automatic PlainBase copy;
      ok = u.randomize();
      `checkd(ok, 1);
      foreach (orig.r[i]) orig.r[i] = i;
      copy = new orig;
      ok = copy.randomize();
      `checkd(ok, 1);
      foreach (orig.r[i]) `checkd(orig.r[i], i);
      `checkd(copy.r != orig.r, 1'b1);
    end

    // Another variable of the base class takes most of its 100 legal values
    begin
      automatic PlainBase b = new;
      automatic bit [255:0] seen = 0;
      repeat (300) begin
        ok = b.randomize();
        `checkd(ok, 1);
        seen[b.x] = 1;
      end
      `checkd($countones(seen) > 75, 1'b1);
    end

    begin
      automatic OtherTypeUnique u = new;
      automatic OtherTypeArray a = new;
      automatic OtherTypeScalar s = new;
      automatic OtherTypeArrayUnique au = new;
      automatic int above3 = 0;
      ok = u.randomize();
      `checkd(ok, 1);
      `checkd(u.r[0] != u.r[1], 1'b1);
      repeat (10) begin
        ok = a.randomize();
        `checkd(ok, 1);
        `checkd(a.r[0] > 100, 1'b1);
        ok = s.randomize();
        `checkd(ok, 1);
        `checkd(s.r > 100, 1'b1);
        ok = au.randomize();
        `checkd(ok, 1);
        `checkd(au.r[0] != au.r[1] && au.r[1] != au.r[2] && au.r[0] != au.r[2], 1'b1);
        if (au.r[0] > 3) ++above3;
      end
      `checkd(above3 > 0, 1'b1);
    end

    // An inline 'unique' only applies to its own randomize() call
    begin
      automatic Inline1 i1 = new;
      automatic Inline2 i2 = new;
      automatic int equal1 = 0;
      automatic int equal2 = 0;
      i1.k = '{0, 1};
      i2.k = '{0, 1};
      repeat (5) begin
        ok = i1.randomize() with {unique {r, k};};
        `checkd(ok, 1);
        `checkd(i1.r[0] + i1.r[1], 2'd1);  // 2 and 3
        `checkd(i1.r[0][1] & i1.r[1][1], 1'b1);
        ok = i2.randomize() with {unique {r, k};};
        `checkd(ok, 1);
        `checkd(i2.r[0], 2'd2);
        `checkd(i2.r[1], 2'd3);
      end
      repeat (100) begin
        ok = i1.randomize();
        `checkd(ok, 1);
        if (i1.r[0] == i1.r[1]) ++equal1;
        ok = i2.randomize();
        `checkd(ok, 1);
        `checkd(i2.r[0] != 3, 1'b1);
        if (i2.r[0] == i2.r[1]) ++equal2;
      end
      `checkd(equal1 > 0 && equal1 < 100, 1'b1);
      `checkd(equal2 > 0 && equal2 < 100, 1'b1);
    end

    // Current values that clash make randomize() fail, without any random variable
    begin
      automatic OnlyNonRand o = new;
      o.wide = '{65'h1_00000000_00000000, 65'h0, 65'h1};
      ok = o.randomize();
      `checkd(ok, 1);
      o.wide[3] = 65'h1_00000000_00000000;
      ok = o.randomize();
      `checkd(ok, 0);
      `checkh(o.wide[1], 65'h1_00000000_00000000);
      `checkh(o.wide[2], 65'h0);
      `checkh(o.wide[3], 65'h1_00000000_00000000);
    end

    // An unrelated random variable takes each of its legal values
    begin
      automatic NonRandAndUnrelated u = new;
      int count[4];
      u.fixed = '{1, 2, 3};
      repeat (300) begin
        ok = u.randomize();
        `checkd(ok, 1);
        ++count[u.x];
      end
      for (int i = 0; i < 3; ++i) `checkd(count[i] > 50, 1'b1);
      `checkd(count[3], 0);
    end

    // Random arrays with the names of such arrays are randomized
    begin
      automatic SameNameOther so = new;
      automatic SameNamePackage sp = new;
      automatic HidesBase hb = new;
      Other::arr = '{3, 1, 0, 2};
      so.arr = '{0, 0};
      sp.arr = '{0, 0};
      hb.arr = '{0, 0};
      repeat (5) begin
        ok = so.randomize();
        `checkd(ok, 1);
        `checkd(so.arr[0], 4'd10);
        `checkd(so.arr[1], 4'd10);
        `checkd(Other::arr[1], 2'd1);
        ok = sp.randomize();
        `checkd(ok, 1);
        `checkd(sp.arr[0], 4'd10);
        `checkd(sp.arr[1], 4'd10);
        ok = hb.randomize();
        `checkd(ok, 1);
        `checkd(hb.arr[0], 4'd10);
        `checkd(hb.arr[1], 4'd10);
        `checkd(hb.base_unchanged(), 1'b1);
      end
    end

    begin
      automatic RandHidesBase rh = new;
      repeat (20) begin
        ok = rh.randomize();
        `checkd(ok, 1);
        foreach (rh.r[i]) foreach (rh.r[j]) if (i != j) `checkh(rh.r[i] == rh.r[j], 1'b0);
      end
    end

    begin
      automatic RandStruct rs = new;
      automatic NonRandUnpacked nu = new;
      ok = rs.randomize();
      `checkd(ok, 1);
      nu.arr[0] = '{1, 2};
      nu.arr[1] = '{3, 4};
      ok = nu.randomize();
      `checkd(ok, 1);
      `checkd(nu.arr[0].a, 4'd1);
      `checkd(nu.arr[0].b, 4'd2);
      `checkd(nu.arr[1].a, 4'd3);
      `checkd(nu.arr[1].b, 4'd4);
      ok = nu.randomize(null);
      `checkd(ok, 1);
      `checkd(nu.arr[0].a, 4'd1);
      `checkd(nu.arr[0].b, 4'd2);
      `checkd(nu.arr[1].a, 4'd3);
      `checkd(nu.arr[1].b, 4'd4);
    end

    begin
      automatic RandUnpacked ru = new;
      automatic int changed = 0;
      ru.k = '{'{1, 2}, '{1, 2}};
      repeat (10) begin
        automatic bit [3:0] last = ru.r[1].b;
        ok = ru.randomize();
        `checkd(ok, 1);
        `checkd(ru.x, 4'd3);
        `checkd(ru.k[0].a, 4'd1);
        `checkd(ru.k[1].b, 4'd2);
        if (ru.r[1].b != last) ++changed;
      end
      `checkd(changed > 0, 1'b1);
    end

    begin
      automatic NonRandPacked np = new;
      np.arr = '{8'h12, 8'h34};
      ok = np.randomize();
      `checkd(ok, 1);
      `checkh(np.arr[0], 8'h12);
      `checkh(np.arr[1], 8'h34);
      np.arr[1] = 8'h12;
      ok = np.randomize();
      `checkd(ok, 0);
    end

    // The local array and the array of the class must each be unique
    begin
      automatic LocalSameName l = new;
      l.arr = '{1, 2};
      repeat (5) begin
        ok = l.wider(8'h11, 8'h21);
        `checkd(ok, 1);
        `checkd(l.x, 4'd3);
        ok = l.same_width(5, 6);
        `checkd(ok, 1);
        `checkd(l.x, 4'd4);
        `checkd(l.arr[0], 4'd1);
        `checkd(l.arr[1], 4'd2);
      end
      ok = l.wider(8'h11, 8'h11);
      `checkd(ok, 0);
      ok = l.same_width(5, 5);
      `checkd(ok, 0);
      l.arr = '{1, 1};
      ok = l.wider(8'h11, 8'h21);
      `checkd(ok, 0);
      ok = l.same_width(5, 6);
      `checkd(ok, 0);
    end

    begin
      automatic LocalEscapedName e = new;
      e.set_nested(1, 2);
      ok = e.wider(8'h11, 8'h21);
      `checkd(ok, 1);
      `checkd(e.x, 4'd5);
      e.set_nested(1, 1);
      ok = e.wider(8'h11, 8'h21);
      `checkd(ok, 0);
    end

    // An inline 'unique' on an array outside the randomized object checks its current values
    begin
      automatic pkg_func::Plain p = new;
      pa::Same::arr = '{3, 1};
      ok = p.randomize() with {
        unique {pa::Same::arr};
        x == 6;
      };
      `checkd(ok, 1);
      `checkd(p.x, 4'd6);
      `checkd(pa::Same::arr == '{3, 1}, 1'b1);
      pa::Same::arr[1] = 3;
      ok = p.randomize() with {unique {pa::Same::arr};};
      `checkd(ok, 0);
      `checkd(pa::Same::arr == '{3, 3}, 1'b1);
    end

    begin
      automatic pkg_func::Plain p = new;
      pkg::arr = '{2, 0, 3, 1};
      ok = p.randomize() with {
        unique {pkg::arr};
        x == 7;
      };
      `checkd(ok, 1);
      `checkd(p.x, 4'd7);
      `checkd(pkg::arr == '{2, 0, 3, 1}, 1'b1);
      pkg::arr[3] = 2;
      ok = p.randomize() with {unique {pkg::arr};};
      `checkd(ok, 0);
      `checkd(pkg::arr == '{2, 0, 3, 2}, 1'b1);
    end

    begin
      automatic pkg_func::Plain p = new;
      ok = pkg_func::local_scoped(p, 1, 2);
      `checkd(ok, 1);
      `checkd(p.x, 4'd8);
      ok = pkg_func::local_scoped(p, 1, 1);
      `checkd(ok, 0);
    end

    begin
      automatic pkg_func::Plain p = new;
      ok = pkg_func::local_plain(p, 1, 2);
      `checkd(ok, 1);
      `checkd(p.x, 4'd9);
      ok = pkg_func::local_plain(p, 1, 1);
      `checkd(ok, 0);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
