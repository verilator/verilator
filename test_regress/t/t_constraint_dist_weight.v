// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-FileCopyrightText: 2026 Kristof Marien
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define check_range(gotv,minv,maxv) do if ((gotv) < (minv) || (gotv) > (maxv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d-%0d\n", `__FILE__,`__LINE__, (gotv), (minv), (maxv)); `stop; end while(0);
// verilog_format: on

class DistScalar;
  rand bit [7:0] x;
  constraint c {
    x dist {
      8'd0 := 1,
      8'd255 := 3
    };
  }
endclass

class DistRange;
  rand bit [7:0] x;
  constraint c {
    x dist {
      [8'd0 : 8'd9] :/ 1,
      [8'd10 : 8'd19] :/ 3
    };
  }
endclass

class DistZeroWeight;
  rand bit [7:0] x;
  constraint c {
    x dist {
      8'd0 := 0,
      8'd1 := 1,
      8'd2 := 1
    };
  }
endclass

class DistAllZeroWeight;
  rand bit [7:0] x;
  constraint c {
    x dist {
      8'd0 := 0,
      8'd1 := 0,
      8'd2 := 0
    };
  }
endclass

class DistVarWeight;
  rand bit [7:0] x;
  int w1, w2;
  constraint c {
    x dist {
      8'd0 := w1,
      8'd255 := w2
    };
  }
endclass

class DistVarWeightRange;
  rand bit [7:0] x;
  int w1, w2;
  constraint c {
    x dist {
      [8'd0 : 8'd9] :/ w1,
      [8'd10 : 8'd19] :/ w2
    };
  }
endclass

class DistVarWeightWithExclusion;
  rand bit [7:0] x;
  constraint c {
    x dist {
      8'd13 := 10,
      8'd10 := 2
    };
  }
  constraint excl {x != 8'd13;}
endclass

// Dist weights that depend on the loop index and on other rand vars use the solved values
// of those vars, not their values from before randomize().
// The array variants give P(0) = 1/2 on "edge" elements (i < first || i >= n - last)
// and P(0) = 1/4 on "inner" elements, so the same checker applies to all of them.
`define IS_EDGE(i, obj) ((i) < (obj).first || (i) >= (obj).n - (obj).last)

class Stats;
  string name;
  int edge_zero, edge_total, inner_zero, inner_total;
  function new(string name);
    this.name = name;
  endfunction
  function void add(bit is_edge, bit is_zero);
    if (is_edge) begin
      edge_total++;
      if (is_zero) edge_zero++;
    end
    else begin
      inner_total++;
      if (is_zero) inner_zero++;
    end
  endfunction
  function void check();
    int edge_pct, inner_pct;
    if (edge_total < 100 || inner_total < 100) begin
      $write("%%Error: %s: too few samples (edge=%0d inner=%0d)\n", name, edge_total, inner_total);
      `stop;
    end
    edge_pct = edge_zero * 100 / edge_total;
    inner_pct = inner_zero * 100 / inner_total;
`ifdef TEST_VERBOSE
    $display("%s: edge P(0)=%0d%% (%0d)  inner P(0)=%0d%% (%0d)", name, edge_pct, edge_total,
             inner_pct, inner_total);
`endif
    `check_range(edge_pct, 38, 62);
    `check_range(inner_pct, 13, 37);
  endfunction
endclass

// Two dynamic arrays, :/ weights computed from the index and other rand vars
class ClsDynDyn;
  rand int unsigned n, first, last;
  rand bit [1:0] a[];
  rand bit [1:0] b[];
  constraint c {
    a.size() == n;
    b.size() == n;
    n inside {[2:8]};
    first inside {[1:n]};
    last inside {[1:n]};
    foreach (a[i]) {
      a[i] dist {
        0 :/ ((i < first || i >= n - last) ? 50 : 25),
        [1:3] :/ ((i < first || i >= n - last) ? 50 : 75)
      };
      b[i] dist {
        0 :/ ((i < first || i >= n - last) ? 50 : 25),
        [1:3] :/ ((i < first || i >= n - last) ? 50 : 75)
      };
    }
  }
endclass

// Dynamic array plus queue, := weights (per value)
class ClsDynQueue;
  rand int unsigned n, first, last;
  rand bit [1:0] a[];
  rand bit [1:0] b[$];
  constraint c {
    a.size() == n;
    b.size() == n;
    n inside {[2:8]};
    first inside {[1:n]};
    last inside {[1:n]};
    foreach (a[i]) {
      a[i] dist {
        0 := ((i < first || i >= n - last) ? 3 : 1),
        [1:3] := 1
      };
      b[i] dist {
        0 := ((i < first || i >= n - last) ? 3 : 1),
        [1:3] := 1
      };
    }
  }
endclass

// Three arrays, weights from non-rand members, wider element type
class ClsThree;
  rand int unsigned n, first, last;
  rand bit [3:0] a[];
  rand bit [3:0] b[];
  rand bit [3:0] c[];
  int edge_w = 50;
  int inner_w = 25;
  constraint c_sz {
    a.size() == n;
    b.size() == n;
    c.size() == n;
    n inside {[2:8]};
    first inside {[1:n]};
    last inside {[1:n]};
  }
  constraint c_dist {
    foreach (a[i]) {
      a[i] dist {
        0 :/ ((i < first || i >= n - last) ? edge_w : inner_w),
        [1:15] :/ ((i < first || i >= n - last) ? 100 - edge_w : 100 - inner_w)
      };
      b[i] dist {
        0 :/ ((i < first || i >= n - last) ? edge_w : inner_w),
        [1:15] :/ ((i < first || i >= n - last) ? 100 - edge_w : 100 - inner_w)
      };
      c[i] dist {
        0 :/ ((i < first || i >= n - last) ? edge_w : inner_w),
        [1:15] :/ ((i < first || i >= n - last) ? 100 - edge_w : 100 - inner_w)
      };
    }
  }
endclass

// Same weights, but the variables they depend on are not random
class ClsFixed;
  int unsigned n = 6, first = 2, last = 2;
  rand bit [1:0] a[];
  rand bit [1:0] b[];
  constraint c {
    a.size() == n;
    b.size() == n;
    foreach (a[i]) {
      a[i] dist {
        0 :/ ((i < first || i >= n - last) ? 50 : 25),
        [1:3] :/ ((i < first || i >= n - last) ? 50 : 75)
      };
      b[i] dist {
        0 :/ ((i < first || i >= n - last) ? 50 : 25),
        [1:3] :/ ((i < first || i >= n - last) ? 50 : 75)
      };
    }
  }
endclass

// Fixed-size array: no resize pass, weights still depend on rand vars
class ClsUnpacked;
  rand int unsigned n, first, last;
  rand bit [1:0] a[8];
  constraint c {
    n == 8;
    first inside {[1:3]};
    last inside {[1:3]};
    foreach (a[i]) {
      a[i] dist {
        0 :/ ((i < first || i >= n - last) ? 50 : 25),
        [1:3] :/ ((i < first || i >= n - last) ? 50 : 75)
      };
    }
  }
endclass

// Total weight depends on a rand var k: P(x == 0) = k / (k + 1). The variants
// differ in how k is declared and whether anything else constrains it.
typedef enum bit [1:0] {
  E0 = 0,
  E1 = 1,
  E2 = 2,
  E3 = 3
} e_t;
typedef struct packed {
  bit [1:0] w;
  bit [1:0] pad;
} s_t;

class ClsTotal;
  rand bit [3:0] k;
  rand bit x;
  constraint c {
    k inside {[1:3]};
    x dist {0 := k, 1 := 1};
  }
endclass

// k is read only by the weight, so no other constraint mentions it
class ClsWeightOnly;
  rand bit [1:0] k;
  rand bit x;
  constraint c {x dist {0 := k, 1 := 1};}
endclass

class ClsEnum;
  rand e_t k;
  rand bit x;
  constraint c {
    k != E0;
    x dist {0 := k, 1 := 1};
  }
endclass

class ClsStatic;
  static rand bit [1:0] k;
  rand bit x;
  constraint c {
    k != 0;
    x dist {0 := k, 1 := 1};
  }
endclass

class ClsStruct;
  rand s_t s;
  rand bit x;
  constraint c {
    s.w != 0;
    x dist {0 := s.w, 1 := 1};
  }
endclass

class ClsBase;
  rand bit [1:0] k;
  constraint c_base {k != 0;}
endclass

class ClsDerived extends ClsBase;
  rand bit x;
  constraint c {x dist {0 := k, 1 := 1};}
endclass

// The dist is inherited: the base class is randomized too, so its constraint is
// lowered before the derived class is processed
class ClsDistBase;
  rand bit [1:0] k;
  rand bit x;
  constraint c_base {
    k != 0;
    x dist {0 := k, 1 := 1};
  }
endclass

class ClsDistDerived extends ClsDistBase;
  rand bit [3:0] other;
  constraint c_derived {other != 0;}
endclass

// A weight read from a variable wider than 64 bits
class ClsWide;
  rand bit [64:0] k;
  rand bit x;
  constraint c {
    k[1:0] != 0;
    k[64:2] == 0;
    x dist {0 := k[1:0], 1 := 1};
  }
endclass

// Weights read through a rand object handle, an array element, and a foreach element
class ClsInner;
  rand bit [1:0] w;
  constraint c_inner {w != 0;}
endclass

class ClsHandle;
  rand ClsInner inner;
  rand bit x;
  constraint c {x dist {0 := inner.w, 1 := 1};}
  function new();
    inner = new;
  endfunction
endclass

class ClsArraySel;
  rand bit [1:0] w[3];
  rand bit x;
  constraint c {
    w[1] != 0;
    x dist {0 := w[1], 1 := 1};
  }
endclass

class ClsForeachSel;
  rand bit [1:0] w[4];
  rand bit x[4];
  constraint c {
    foreach (x[i]) {
      w[i] != 0;
      x[i] dist {0 := w[i], 1 := 1};
    }
  }
endclass

// A constraint on a member of a rand object must still hold
class ClsCfg;
  rand bit [1:0] k;
endclass

class ClsGlobal;
  rand ClsCfg cfg;
  rand bit [1:0] k;
  rand bit x;
  constraint c {
    cfg.k <= 1;
    x dist {0 := k, 1 := 1};
  }
  function new();
    cfg = new;
  endfunction
endclass

// Weights from rand vars inside a foreach over a fixed-size array
class ClsForeachRandWeight;
  rand int unsigned arr[4];
  rand int unsigned wgt_zero;
  rand int unsigned wgt_nonzero;
  constraint wgt_c {
    wgt_zero inside {[1:10]};
    wgt_nonzero inside {[1:10]};
  }
  constraint dist_foreach_c {
    foreach (arr[i]) {
      arr[i] dist {0 :/ wgt_zero, [1:15] :/ wgt_nonzero};
    }
  }
endclass

`define CHECK_SIZES(obj) \
  `check_range(obj.n, 2, 8); \
  `check_range(obj.first, 1, obj.n); \
  `check_range(obj.last, 1, obj.n);

// Counts, per element, solves where two arrays drew different buckets.
// A draw shared between arrays would give 0.
`define COUNT_DIFF(diff, x, y) \
  foreach (x[i]) if ((x[i] == 0) != (y[i] == 0)) diff++;

// P(x == 0) = k / (k + 1) for every k in [lo:3]
class TotalStats;
  string name;
  int zero[4], total[4];
  function new(string name);
    this.name = name;
  endfunction
  function void add(int k, bit is_zero);
    total[k]++;
    if (is_zero) zero[k]++;
  endfunction
  function void check(int lo, int min_samples);
    int pct;
    for (int k = lo; k <= 3; k++) begin
      if (total[k] < min_samples) begin
        $write("%%Error: %s: too few samples for k=%0d (%0d)\n", name, k, total[k]);
        `stop;
      end
      pct = zero[k] * 100 / total[k];
`ifdef TEST_VERBOSE
      $display("%s: k=%0d P(0)=%0d%% (%0d)", name, k, pct, total[k]);
`endif
      `check_range(pct, k * 100 / (k + 1) - 12, k * 100 / (k + 1) + 12);
    end
  endfunction
endclass

`define CHECK_TOTAL(cls, kexpr, lo) \
    begin \
      static cls obj = new; \
      static TotalStats stats = new(`"cls`"); \
      repeat (3 * ITERS) begin \
        randomize_result = obj.randomize(); \
        `checkd(randomize_result, 1); \
        stats.add(int'(kexpr), obj.x == 0); \
      end \
      stats.check(lo, ITERS / 2); \
    end

module t;
  localparam int ITERS = 400;

  initial begin
    DistScalar sc;
    DistRange rg;
    DistZeroWeight zw;
    DistAllZeroWeight azw;
    DistVarWeight vw;
    DistVarWeightRange vwr;
    DistVarWeightWithExclusion vwwe;
    int count_high;
    int count_range_high;
    int total;
    int randomize_result;

    total = 2000;

    // := scalar weights: expect ~75% for value 255
    sc = new;
    count_high = 0;
    repeat (total) begin
      randomize_result = sc.randomize();
      `checkd(randomize_result, 1);
      if (sc.x == 8'd255) count_high++;
      else `checkd(sc.x, 0);
    end
    `check_range(count_high, total * 60 / 100, total * 90 / 100);

    // :/ range weights: expect ~75% in [10:19]
    rg = new;
    count_range_high = 0;
    repeat (total) begin
      randomize_result = rg.randomize();
      `checkd(randomize_result, 1);
      if (rg.x >= 8'd10 && rg.x <= 8'd19) count_range_high++;
      else if (rg.x > 8'd9) begin
        $write("%%Error: x=%0d outside valid range [0:19]\n", rg.x);
        `stop;
      end
    end
    `check_range(count_range_high, total * 60 / 100, total * 90 / 100);

    // Zero weight: value 0 must never appear
    zw = new;
    repeat (total) begin
      randomize_result = zw.randomize();
      `checkd(randomize_result, 1);
      if (zw.x == 8'd0) begin
        $write("%%Error: zero-weight value 0 was selected\n");
        `stop;
      end
      `check_range(zw.x, 1, 2);
    end

    // All-zero weights: dist constraint is effectively unconstrained, randomize succeeds
    azw = new;
    repeat (20) begin
      randomize_result = azw.randomize();
      `checkd(randomize_result, 1);
    end

    // Variable := scalar weights: w1=1, w2=3 => expect ~75% for value 255
    vw = new;
    vw.w1 = 1;
    vw.w2 = 3;
    count_high = 0;
    repeat (total) begin
      randomize_result = vw.randomize();
      `checkd(randomize_result, 1);
      if (vw.x == 8'd255) count_high++;
      else `checkd(vw.x, 0);
    end
    `check_range(count_high, total * 60 / 100, total * 90 / 100);

    // Variable :/ range weights: w1=1, w2=3 => expect ~75% in [10:19]
    vwr = new;
    vwr.w1 = 1;
    vwr.w2 = 3;
    count_range_high = 0;
    repeat (total) begin
      randomize_result = vwr.randomize();
      `checkd(randomize_result, 1);
      if (vwr.x >= 8'd10 && vwr.x <= 8'd19) count_range_high++;
      else if (vwr.x > 8'd9) begin
        $write("%%Error: x=%0d outside valid range [0:19]\n", vwr.x);
        `stop;
      end
    end
    `check_range(count_range_high, total * 60 / 100, total * 90 / 100);

    vwwe = new;
    repeat (total) begin
      randomize_result = vwwe.randomize();
      `checkd(randomize_result, 1);
      `checkd(vwwe.x, 8'd10);
    end

    begin
      static ClsFixed obj = new;
      static Stats s_a = new("fixed.a"), s_b = new("fixed.b");
      static int diff = 0;
      repeat (ITERS) begin
        randomize_result = obj.randomize();
        `checkd(randomize_result, 1);
        `checkd(obj.a.size(), obj.n);
        `checkd(obj.b.size(), obj.n);
        foreach (obj.a[i]) begin
          s_a.add(`IS_EDGE(i, obj), obj.a[i] == 0);
          s_b.add(`IS_EDGE(i, obj), obj.b[i] == 0);
        end
        `COUNT_DIFF(diff, obj.a, obj.b);
      end
      s_a.check();
      s_b.check();
      if (diff == 0) begin
        $write("%%Error: fixed: a/b always share bucket\n");
        `stop;
      end
    end

    begin
      static ClsDynDyn obj = new;
      static Stats s_a = new("dyndyn.a"), s_b = new("dyndyn.b");
      static int diff = 0;
      repeat (ITERS) begin
        randomize_result = obj.randomize();
        `checkd(randomize_result, 1);
        `CHECK_SIZES(obj);
        `checkd(obj.a.size(), obj.n);
        `checkd(obj.b.size(), obj.n);
        foreach (obj.a[i]) begin
          s_a.add(`IS_EDGE(i, obj), obj.a[i] == 0);
          s_b.add(`IS_EDGE(i, obj), obj.b[i] == 0);
        end
        `COUNT_DIFF(diff, obj.a, obj.b);
      end
      s_a.check();
      s_b.check();
      if (diff == 0) begin
        $write("%%Error: dyndyn: a/b always share bucket\n");
        `stop;
      end
    end

    begin
      static ClsDynQueue obj = new;
      static Stats s_a = new("dynq.a"), s_b = new("dynq.b");
      static int diff = 0;
      repeat (ITERS) begin
        randomize_result = obj.randomize();
        `checkd(randomize_result, 1);
        `CHECK_SIZES(obj);
        `checkd(obj.a.size(), obj.n);
        `checkd(obj.b.size(), obj.n);
        foreach (obj.a[i]) begin
          s_a.add(`IS_EDGE(i, obj), obj.a[i] == 0);
          s_b.add(`IS_EDGE(i, obj), obj.b[i] == 0);
        end
        `COUNT_DIFF(diff, obj.a, obj.b);
      end
      s_a.check();
      s_b.check();
      if (diff == 0) begin
        $write("%%Error: dynq: a/b always share bucket\n");
        `stop;
      end
    end

    begin
      static ClsThree obj = new;
      static Stats s_a = new("three.a"), s_b = new("three.b"), s_c = new("three.c");
      static int diff_ab = 0, diff_bc = 0;
      repeat (ITERS) begin
        randomize_result = obj.randomize();
        `checkd(randomize_result, 1);
        `CHECK_SIZES(obj);
        `checkd(obj.a.size(), obj.n);
        `checkd(obj.b.size(), obj.n);
        `checkd(obj.c.size(), obj.n);
        foreach (obj.a[i]) begin
          s_a.add(`IS_EDGE(i, obj), obj.a[i] == 0);
          s_b.add(`IS_EDGE(i, obj), obj.b[i] == 0);
          s_c.add(`IS_EDGE(i, obj), obj.c[i] == 0);
        end
        `COUNT_DIFF(diff_ab, obj.a, obj.b);
        `COUNT_DIFF(diff_bc, obj.b, obj.c);
      end
      s_a.check();
      s_b.check();
      s_c.check();
      if (diff_ab == 0 || diff_bc == 0) begin
        $write("%%Error: three: arrays always share bucket\n");
        `stop;
      end
    end

    begin
      static ClsUnpacked obj = new;
      static Stats s_a = new("unpacked.a");
      repeat (ITERS) begin
        randomize_result = obj.randomize();
        `checkd(randomize_result, 1);
        `CHECK_SIZES(obj);
        foreach (obj.a[i]) s_a.add(`IS_EDGE(i, obj), obj.a[i] == 0);
      end
      s_a.check();
    end

    `CHECK_TOTAL(ClsTotal, obj.k, 1)
    `CHECK_TOTAL(ClsWeightOnly, obj.k, 0)
    `CHECK_TOTAL(ClsEnum, obj.k, 1)
    `CHECK_TOTAL(ClsStatic, obj.k, 1)
    `CHECK_TOTAL(ClsStruct, obj.s.w, 1)
    `CHECK_TOTAL(ClsDerived, obj.k, 1)
    `CHECK_TOTAL(ClsDistBase, obj.k, 1)
    `CHECK_TOTAL(ClsDistDerived, obj.k, 1)
    `CHECK_TOTAL(ClsWide, obj.k[1:0], 1)

    `CHECK_TOTAL(ClsHandle, obj.inner.w, 1)
    `CHECK_TOTAL(ClsArraySel, obj.w[1], 1)
    `CHECK_TOTAL(ClsGlobal, obj.k, 0)

    begin
      static ClsGlobal obj = new;
      repeat (ITERS) begin
        randomize_result = obj.randomize();
        `checkd(randomize_result, 1);
        `checkd(obj.cfg.k <= 1, 1);
      end
    end

    begin
      static ClsForeachSel obj = new;
      static TotalStats stats = new("ClsForeachSel");
      repeat (ITERS) begin
        randomize_result = obj.randomize();
        `checkd(randomize_result, 1);
        foreach (obj.x[i]) stats.add(int'(obj.w[i]), obj.x[i] == 0);
      end
      stats.check(1, ITERS / 2);
    end

    begin
      static ClsForeachRandWeight obj = new;
      repeat (ITERS) begin
        randomize_result = obj.randomize();
        `checkd(randomize_result, 1);
        foreach (obj.arr[i]) `checkd(obj.arr[i] <= 15, 1);
      end
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
