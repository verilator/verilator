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
  constraint c {lnf dist {[0 : 20] :/ 1, [100 : 127] :/ 2};}
  constraint c_rand_set {
    lnf dist {[lo : 20] :/ 1};
    lnf dist {[0 : hi] :/ 1};
    lnf dist {1 := 1, v := 1};
  }
  constraint c_soft {if (d > 0) soft lnf dist {7'd1 := 1};}
endclass

class RandHolder;
  rand bit [7:0] x;
endclass

class MidHolder;
  RandHolder h = new;
endclass

class StateChain;
  rand MidHolder m = new;
  bit en;
  constraint c {
    m.h.x dist {8'd5 := 1, [8'd10 : 8'd12] :/ 3};
    soft m.h.x dist {8'd6 := 1};
    if (en) m.h.x dist {8'd7 := 1};
  }
endclass

class Guarded;
  rand bit [3:0] r;
  Mixed m;
  constraint c_if {if (m != null) m.nf dist {5 := 1, 70 := 1};}
  constraint c_else {
    if (m == null) r != 4'd3;
    else m.nf dist {5 := 1, 70 := 1};
  }
  constraint c_impl {(m != null) -> m.nf dist {5 := 1, 70 := 1};}
  constraint c_and {if (r > 4'd3 && m != null) m.nf dist {5 := 1};}
endclass

class GuardedRandItem;
  rand bit [2:0] v;
  bit [2:0] held;
  bit en, clash;
  constraint c {
    v dist {
      3'd2 := 1,
      3'd5 := 1
    };
    if (en)
    (~held) dist {v := 1};
    else
    v == 3'd2;
    if (clash) v == 3'd2;
  }
endclass

class GuardedNullableRandItem;
  Mixed m;
  rand uint item;
  constraint c {
    if (m != null)
    m.nf dist {item := 1};
  }
endclass

class ZeroWeights;
  rand bit r;
  bit [3:0] zc = 5, zr = 5;
  int w;
  constraint c_const {zc dist {4'd5 := 0};}
  constraint c_runtime {zr dist {4'd5 := w};}
endclass

// verilator lint_on NONSTD

module t;
  int ok;
  initial begin
    // Value kept, and a value outside the set fails.
    begin
      automatic NonRandMember nr = new;
      nr.m.nf = 5;
      ok = nr.randomize();
      `checkd(ok, 1);
      `checkd(nr.m.nf, 5);
      nr.m.nf = 6;
      ok = nr.randomize();
      `checkd(ok, 0);
      `checkd(nr.m.nf, 6);
    end

    // Same, for a non-rand member of this object; random bounds and values of the set are
    // solved.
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

    // Same, behind a non-rand handle of a rand object; a soft check is dropped and a guarded
    // one applies only when its guard holds.
    begin
      automatic StateChain sc = new;
      sc.m.h.x = 11;
      ok = sc.randomize();
      `checkd(ok, 1);
      `checkd(sc.m.h.x, 11);
      sc.en = 1;
      ok = sc.randomize();
      `checkd(ok, 0);
    end

    // A value is read only where the guards around it hold, so a null handle is not read.
    begin
      automatic Guarded gd = new;
      ok = gd.randomize();
      `checkd(ok, 1);
      `checkd(gd.r != 3, 1'b1);
      gd.m = new;
      gd.m.nf = 70;
      ok = gd.randomize();
      `checkd(ok, 1);
      `checkd(gd.r <= 3, 1'b1);
      gd.m.nf = 6;
      ok = gd.randomize();
      `checkd(ok, 0);
    end

    // The guard controls whether membership constrains the new random value.
    begin
      automatic GuardedRandItem gr = new;
      gr.held = 3'd2;
      ok = gr.randomize();
      `checkd(ok, 1);
      `checkd(gr.v, 2);
      gr.en = 1;
      gr.v = 3'd2;
      ok = gr.randomize();
      `checkd(ok, 1);
      `checkd(gr.v, 5);
      `checkd(gr.held, 2);
      gr.clash = 1;
      gr.v = 3'd5;
      ok = gr.randomize();
      `checkd(ok, 0);
      `checkd(gr.v, 5);
      `checkd(gr.held, 2);
    end

    // The disabled guard must not read a null handle, even with a random item.
    begin
      automatic GuardedNullableRandItem gn = new;
      ok = gn.randomize();
      `checkd(ok, 1);
      `checkd(gn.m == null, 1'b1);
      gn.m = new;
      gn.m.nf = 5;
      gn.item = 2;
      ok = gn.randomize();
      `checkd(ok, 1);
      `checkd(gn.item, 5);
      `checkd(gn.m.nf, 5);
    end

    // No value has a nonzero weight, so every value is outside the set.
    begin
      automatic ZeroWeights zw = new;
      zw.constraint_mode(0);
      zw.c_const.constraint_mode(1);
      ok = zw.randomize();
      `checkd(ok, 0);
      zw.c_const.constraint_mode(0);
      zw.c_runtime.constraint_mode(1);
      ok = zw.randomize();
      `checkd(ok, 0);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
