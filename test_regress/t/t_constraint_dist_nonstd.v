// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Aditya Shevade
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// A dist on an expression without a random variable only checks its value
typedef int unsigned uint;

class Mixed;
  rand uint d;
  uint nf;
endclass

class NonRandMember;
  rand Mixed m;
  constraint c {
    m.nf dist {
      5 := 9,
      70 := 1
    };
  }
  function new();
    m = new;
  endfunction
endclass

// verilator lint_off NONSTD
class NonRandLocal;
  rand uint d;
  rand bit [6:0] lo, hi, v;
  bit [6:0] lnf;
  constraint c {
    lnf dist {
      [0 : 20] :/ 1,
      [100 : 127] :/ 2
    };
  }
  constraint c_rand_set {
    lnf dist {[lo : 20] :/ 1};
    lnf dist {[0 : hi] :/ 1};
    lnf dist {
      1 := 1,
      v := 1
    };
  }
endclass

class NonRandElems;
  rand bit [3:0] r;
  int fa[3];
  int dq[$];
  int dd[];
  int aa[int];
  typedef struct packed {
    bit [2:0] k;
    byte v;
  } kv_t;
  kv_t s;
  constraint c {
    foreach (fa[i]) {
      fa[i] dist {
        [1 : 3] :/ 1,
        9 := 1
      };
    }
    foreach (dq[i]) {
      dq[i] dist {
        40 := 1,
        [50 : 60] :/ 3
      };
    }
    foreach (dd[i]) {
      dd[i] dist {
        [1 : 3] :/ 1,
        9 := 1
      };
    }
    foreach (aa[i]) {
      aa[i] dist {
        [1 : 3] :/ 1,
        9 := 1
      };
    }
    s.v dist {
      8'sd7 := 1,
      -8'sd17 := 1
    };
  }
endclass

class ArrHolder;
  rand bit [3:0] q;
  int arr[3];
endclass

class HandleArr;
  rand ArrHolder m = new;
  constraint c {
    foreach (m.arr[i]) {
      m.arr[i] dist {
        [1 : 3] :/ 1,
        9 := 1
      };
    }
  }
endclass

class RandHolder;
  rand bit [7:0] x;
  bit [7:0] y;
endclass

class StateHandle;
  RandHolder h = new;
  rand bit [3:0] r;
  constraint c {
    h.y dist {
      8'd1 := 1,
      8'd2 := 1
    };
  }
endclass

class MidHolder;
  RandHolder h = new;
endclass

class StateChain;
  rand MidHolder m = new;
  bit en;
  constraint c {
    m.h.y dist {
      8'd5 := 1,
      [8'd10 : 8'd12] :/ 3
    };
    soft m.h.y dist {8'd6 := 1};
    if (en) m.h.y dist {8'd7 := 1};
  }
endclass

class CompIdx;
  rand bit [3:0] r;
  bit [7:0] arr[4];
  bit [1:0] si;
  constraint c {
    arr[si+1] dist {
      [3 : 4] :/ 1,
      8'd9 := 1
    };
  }
endclass

class RandFunc;
  rand bit [7:0] x;
  function bit [7:0] f();
    return x;
  endfunction
  constraint c {
    f() dist {
      8'd5 := 1,
      8'd10 := 1
    };
  }
  constraint c_x {x < 8'd100;}
endclass

typedef struct {
  bit [6:0] f;
  int g;
} us_t;

class UnpackedMember;
  us_t ns;
  rand bit [3:0] r;
  constraint c {
    ns.f dist {
      7'd3 := 1,
      7'd99 := 3
    };
  }
endclass

class SoftState;
  rand bit [5:0] x;
  bit [5:0] sf;
  constraint c {
    soft sf dist {
      6'd7 := 1,
      6'd40 := 1
    };
    soft x == 6'd9;
  }
endclass

class ZeroWeights;
  rand bit r;
  bit [3:0] zc = 5, zr = 5;
  int w;
  bit g = 1;
  RandHolder h = new;
  constraint c_const {
    zc dist {
      4'd5 := 0
    };
  }
  constraint c_runtime {
    zr dist {
      4'd5 := w
    };
  }
  constraint c_expr {
    zc dist {
      4'd5 := 2 - 2,
      4'd9 := 0 * 7
    };
  }
  // verilog_format: off
  constraint c_impl {g -> h.y dist {8'd5 := 2 - 2};}
  // verilog_format: on
endclass

class NullGuard;
  rand bit r;
  Mixed m;
  constraint c {
    if (m != null) {
      m.nf dist {
        5 := 1,
        70 := 1
      };
    }
  }
endclass

class NullHandle;
  rand bit r;
  Mixed m;
  Mixed ma[1];
  constraint c {
    m.nf dist {
      5 := 1
    };
  }
  constraint c_elem {
    ma[0].nf dist {
      5 := 1
    };
  }
endclass

class SoftRandGuard;
  rand bit r;
  int s = 5;
  constraint c {
    if (r) {
      soft s dist {1 := 1};
    }
  }
endclass

class SoftStateGuard;
  rand bit r;
  int s = 5;
  int k = 0;
  constraint c {
    if (k > 0) {
      r == 1;
    } else {
      soft s dist {1 := 1};
    }
  }
endclass

class AliasSelf;
  rand bit [3:0] x;
  int s = 5;
  AliasSelf h;
  constraint c {
    if (h.x > 3) {
      s dist {1 := 1};
    }
  }
  function new();
    h = this;
  endfunction
endclass

class WithRand;
  rand int x;
  int na[1];
  int s = 9;
  constraint c {
    na.sum() with (x) dist {
      [1 : 3] :/ 1
    };
  }
  constraint c_guard {
    if ((na.sum() with (x)) > 5) {
      s dist {[1 : 3] :/ 1};
    }
  }
endclass

// verilator lint_on NONSTD

module t;
  int ok;
  initial begin
    // Value kept, and a value outside the set fails.
    begin
      automatic NonRandMember nr = new;
      nr.m.nf = 5;
      for (int i = 0; i < 20; ++i) begin
        ok = nr.randomize();
        `checkd(ok, 1);
        `checkd(nr.m.nf, 5);
      end
      nr.m.nf = 6;
      ok = nr.randomize();
      `checkd(ok, 0);
      `checkd(nr.m.nf, 6);
    end

    // Same, for a non-rand member of this object; random bounds and values of the set are solved.
    begin
      automatic NonRandLocal nl = new;
      nl.lnf = 15;
      for (int i = 0; i < 20; ++i) begin
        ok = nl.randomize();
        `checkd(ok, 1);
        `checkd(nl.lnf, 15);
        `checkd(nl.lo <= 15 && nl.hi >= 15, 1'b1);
        `checkd(nl.v, 15);
      end
      nl.lnf = 21;
      ok = nl.randomize();
      `checkd(ok, 0);
      `checkd(nl.lnf, 21);
    end

    // Same, for elements of non-rand fixed, queue, dynamic and associative arrays and a
    // packed struct member.
    begin
      automatic NonRandElems ne = new;
      ne.fa = '{2, 9, 1};
      ne.dq = '{40, 55};
      ne.dd = '{3, 9};
      ne.aa[-5] = 9;
      ne.aa[7] = 1;
      ne.s = '{k: 3'd5, v: -8'sd17};
      for (int i = 0; i < 20; ++i) begin
        ok = ne.randomize();
        `checkd(ok, 1);
        `checkd(ne.fa[1], 9);
        `checkd(ne.dq[1], 55);
        `checkd(ne.dd[0], 3);
        `checkd(ne.aa[-5], 9);
        `checkd(ne.aa[7], 1);
        `checkd(ne.s.v, -17);
        `checkd(ne.s.k, 5);
      end
      ne.fa[2] = 4;
      ok = ne.randomize();
      `checkd(ok, 0);
      `checkd(ne.fa[2], 4);
      ne.fa[2] = 3;
      ne.dq.push_back(61);
      ok = ne.randomize();
      `checkd(ok, 0);
      `checkd(ne.dq[2], 61);
    end

    // Same, for elements of a non-rand array of an object behind a rand handle.
    begin
      automatic HandleArr ha = new;
      ha.m.arr = '{2, 9, 1};
      for (int i = 0; i < 20; ++i) begin
        ok = ha.randomize();
        `checkd(ok, 1);
        `checkd(ha.m.arr[0], 2);
        `checkd(ha.m.arr[1], 9);
        `checkd(ha.m.arr[2], 1);
      end
      ha.m.arr[0] = 4;
      ok = ha.randomize();
      `checkd(ok, 0);
      `checkd(ha.m.arr[0], 4);
    end

    // Same, for a member of an object behind a non-rand handle.
    begin
      automatic StateHandle sh = new;
      sh.h.y = 2;
      for (int i = 0; i < 20; ++i) begin
        ok = sh.randomize();
        `checkd(ok, 1);
        `checkd(sh.h.y, 2);
      end
      sh.h.y = 3;
      ok = sh.randomize();
      `checkd(ok, 0);
      `checkd(sh.h.y, 3);
    end

    // Same, behind a non-rand handle of a rand object; a soft check is dropped and a guarded
    // one applies only when its guard holds.
    begin
      automatic StateChain sc = new;
      sc.m.h.y = 11;
      ok = sc.randomize();
      `checkd(ok, 1);
      `checkd(sc.m.h.y, 11);
      sc.en = 1;
      ok = sc.randomize();
      `checkd(ok, 0);
      sc.en = 0;
      sc.m.h.y = 7;
      ok = sc.randomize();
      `checkd(ok, 0);
      `checkd(sc.m.h.y, 7);
    end

    // Same, for an element of a non-rand array at a computed index.
    begin
      automatic CompIdx ci = new;
      ci.arr = '{0, 4, 9, 7};
      for (int i = 0; i < 20; ++i) begin
        ok = ci.randomize();
        `checkd(ok, 1);
        `checkd(ci.arr[1], 4);
      end
      ci.si = 2;
      ok = ci.randomize();
      `checkd(ok, 0);
      `checkd(ci.arr[3], 7);
    end

    // Same, for a function call, whose value is state.
    begin
      automatic RandFunc rf = new;
      rf.x = 10;
      ok = rf.randomize();
      `checkd(ok, 1);
      rf.x = 7;
      ok = rf.randomize();
      `checkd(ok, 0);
      `checkd(rf.x, 7);
    end

    // Same, for a member of a non-rand unpacked struct.
    begin
      automatic UnpackedMember um = new;
      um.ns.f = 99;
      um.ns.g = 12;
      for (int i = 0; i < 20; ++i) begin
        ok = um.randomize();
        `checkd(ok, 1);
        `checkd(um.ns.f, 99);
        `checkd(um.ns.g, 12);
      end
      um.ns.f = 4;
      ok = um.randomize();
      `checkd(ok, 0);
      `checkd(um.ns.f, 4);
    end

    // A soft dist is dropped when the value is outside the set, and the value is kept.
    begin
      automatic SoftState ss = new;
      ss.sf = 40;
      ok = ss.randomize();
      `checkd(ok, 1);
      `checkd(ss.sf, 40);
      `checkd(ss.x, 9);
      ss.sf = 8;
      for (int i = 0; i < 20; ++i) begin
        ok = ss.randomize();
        `checkd(ok, 1);
        `checkd(ss.sf, 8);
        `checkd(ss.x, 9);
      end
    end

    // No value has a nonzero weight, so every value is outside the set.
    begin
      automatic ZeroWeights zw = new;
      zw.h.y = 5;
      zw.constraint_mode(0);
      zw.c_const.constraint_mode(1);
      ok = zw.randomize();
      `checkd(ok, 0);
      zw.c_const.constraint_mode(0);
      zw.c_runtime.constraint_mode(1);
      ok = zw.randomize();
      `checkd(ok, 0);
      zw.c_runtime.constraint_mode(0);
      zw.c_expr.constraint_mode(1);
      ok = zw.randomize();
      `checkd(ok, 0);
      zw.c_expr.constraint_mode(0);
      zw.c_impl.constraint_mode(1);
      ok = zw.randomize();
      `checkd(ok, 0);
    end

    // The member is read only where its guard holds.
    begin
      automatic NullGuard ng = new;
      ok = ng.randomize();
      `checkd(ok, 1);
      ng.m = new;
      ng.m.nf = 70;
      ok = ng.randomize();
      `checkd(ok, 1);
      `checkd(ng.m.nf, 70);
      ng.m.nf = 6;
      ok = ng.randomize();
      `checkd(ok, 0);
      `checkd(ng.m.nf, 6);
    end

    // A null handle on the way to the value fails the check.
    begin
      automatic NullHandle nh = new;
      ok = nh.randomize();
      `checkd(ok, 0);
    end

    // A soft dist under a random guard does not stop a hard constraint.
    begin
      automatic SoftRandGuard sg = new;
      ok = sg.randomize() with {r == 1;};
      `checkd(ok, 1);
      `checkd(sg.r, 1);
    end

    // A failing soft check under a guard without a random variable is dropped.
    begin
      automatic SoftStateGuard sg = new;
      ok = sg.randomize();
      `checkd(ok, 1);
      `checkd(sg.s, 5);
    end

    // A rand member read through a handle to the object being randomized is solved for.
    begin
      automatic AliasSelf as = new;
      ok = as.randomize();
      `checkd(ok, 1);
      as.h = null;
    end

    // A with clause reading a rand variable, in a dist or its guard, is solved for.
    begin
      automatic WithRand wr = new;
      wr.x = 7;
      ok = wr.randomize();
      `checkd(ok, 1);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
