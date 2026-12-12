// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define check_range(gotv,minv,maxv) do if ((gotv) < (minv) || (gotv) > (maxv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d-%0d\n", `__FILE__,`__LINE__, (gotv), (minv), (maxv)); `stop; end while(0);
`define check_rand(cl, field) \
begin \
   automatic longint prev_result; \
   automatic int ok; \
   automatic int randomize_result; \
   randomize_result = cl.randomize(); \
   `checkd(randomize_result, 1) \
   prev_result = longint'(field); \
   repeat(9) begin \
      longint result; \
      randomize_result = cl.randomize(); \
      `checkd(randomize_result, 1) \
      result = longint'(field); \
      if (result != prev_result) ok = 1; \
      prev_result = result; \
   end \
   `checkd(ok, 1) \
end
// verilog_format: on

// IEEE 1800-2023 18.8: the rand_mode of a static random variable is shared across instances.

class Simple;
  static rand int sx;
  rand int dy;
  constraint c {
    sx > 0;
    sx < 12;
    dy > 100;
    dy < 200;
  }
endclass

class Base;
  static rand bit [3:0] base_sx;
  rand bit [3:0] base_dy;
  constraint base_c {
    base_sx > 0;
    base_dy > 0;
  }
endclass

class Derived extends Base;
  rand bit [3:0] der_dy;
  constraint der_c {der_dy > 0;}
endclass

// Class with ONLY static rand members; exercises class-level rand_mode() with
// no per-instance mode array.
class StaticOnly;
  static rand bit [3:0] sa;
  static rand bit [3:0] sb;
  constraint c {
    sa > 0;
    sb > 0;
  }
endclass

// Base with two static rand vars exercises non-zero index in the shared static array.
class BaseTwo;
  static rand bit [3:0] base2_a;
  static rand bit [3:0] base2_b;
  rand bit [3:0] base2_dy;
  constraint c {
    base2_a > 0;
    base2_b > 0;
    base2_dy > 0;
  }
endclass

class DerivedTwo extends BaseTwo;
  rand bit [3:0] der2_dy;
  constraint dc {der2_dy > 0;}
endclass

// No constraint blocks: inline randomize-with must still flush static rand_mode.
class StaticNoConstraint;
  static rand bit [3:0] snc_s;
  rand bit [3:0] snc_d;
endclass

// Base + Derived each declare a static rand var; per-root max-count init must size for both.
class BaseS;
  static rand bit [3:0] base_s;
  constraint c {base_s > 0;}
endclass

class DerivedS extends BaseS;
  static rand bit [3:0] der_s;
  constraint c2 {der_s > 0;}
endclass

class Owner;
  rand Simple s = new;
endclass

// Static rand var of a rand member whose class is only randomized through the holders
class ModeCfg;
  static rand bit [3:0] g;
  constraint c {g > 0;}
endclass

class ModeHolder;
  rand ModeCfg s = new;
endclass

// The holder's own static rand var must not share rand_mode with the member's
class ModeStaticHolder;
  rand ModeCfg s = new;
  static rand bit [3:0] k;
endclass

package array_choice_pkg;
  bit use_left[] = '{1, 0};
  let second(values) = values[1];
endpackage

class StaticLookup;
  static rand bit [3:0] entries[2];
  static rand bit [3:0] dyn_entries[];
  static rand bit [3:0] queue_entries[$];
  static rand bit [3:0] assoc_entries[int];
  rand bit [3:0] selected, dyn_selected, queue_selected, assoc_selected;
  rand bit [3:0] left[2], right[2];
  bit use_left[] = '{0, 1};
  int index;
  constraint lookup {
    entries[0] == 3;
    selected == entries[index];
    dyn_selected == dyn_entries[index];
    queue_selected == queue_entries[index];
    assoc_selected == assoc_entries[index];
    array_choice_pkg::second(use_left[index] ? left : right) == 3;
    array_choice_pkg::second(array_choice_pkg::use_left[index] ? left : right) == 9;
  }
endclass

module t;
  Simple s1, s2;
  Derived d1, d2;
  StaticOnly so1, so2;
  BaseS bs1;
  DerivedS ds1, ds2;
  DerivedTwo dt1;
  StaticNoConstraint snc1;
  Owner o1, o2;
  int saved_sx, saved_dy, rok;
  bit [3:0] saved_base_sx, saved_base_s, saved_der_s, saved_base2_b;

  initial begin
    s1 = new;
    s2 = new;

    // ---- Test: getter on static rand var (initial state is enabled)
    `checkd(s1.sx.rand_mode(), 1);
    `checkd(s2.sx.rand_mode(), 1);

    // ---- Test: randomize() with all rand_modes enabled satisfies constraints
    repeat (20) begin
      rok = s1.randomize();
      `checkd(rok, 1);
      `check_range(Simple::sx, 1, 11);
      `check_range(s1.dy, 101, 199);
    end

    // ---- Test: per-member set on a static rand var is shared across instances
    s1.sx.rand_mode(0);
    `checkd(s1.sx.rand_mode(), 0);
    `checkd(s2.sx.rand_mode(), 0);

    // Non-static dy stays independent on each instance
    `checkd(s1.dy.rand_mode(), 1);
    `checkd(s2.dy.rand_mode(), 1);

    // ---- Test: solver respects rand_mode(0) on static rand var.
    // sx is currently a valid value from Test 2; with rand_mode disabled it
    // must stay at that value across multiple randomize() calls.
    saved_sx = Simple::sx;
    repeat (20) begin
      rok = s1.randomize();
      `checkd(rok, 1);
      `checkd(Simple::sx, saved_sx);
      `check_range(s1.dy, 101, 199);
    end

    // Re-enable rand_mode for sx via the OTHER instance (sharing test).
    s2.sx.rand_mode(1);
    `checkd(s1.sx.rand_mode(), 1);

    repeat (20) begin
      rok = s1.randomize();
      `checkd(rok, 1);
      `check_range(Simple::sx, 1, 11);
      `check_range(s1.dy, 101, 199);
    end

    // ---- Test: class-level obj.rand_mode(0) flushes both per-instance
    // and static arrays. Disable everything on s1.
    s1.rand_mode(0);
    `checkd(s1.sx.rand_mode(), 0);
    `checkd(s1.dy.rand_mode(), 0);
    // Static sx is shared, so s2 sees it disabled too.
    `checkd(s2.sx.rand_mode(), 0);
    // Non-static dy on s2 is independent of s1's class-level call.
    `checkd(s2.dy.rand_mode(), 1);

    // Re-randomize s1 with everything off - both fields unchanged.
    saved_sx = Simple::sx;
    saved_dy = s1.dy;
    repeat (10) begin
      rok = s1.randomize();
      `checkd(rok, 1);
      `checkd(Simple::sx, saved_sx);
      `checkd(s1.dy, saved_dy);
    end

    // Class-level enable resets both arrays to 1.
    s1.rand_mode(1);
    `checkd(s1.sx.rand_mode(), 1);
    `checkd(s1.dy.rand_mode(), 1);
    `checkd(s2.sx.rand_mode(), 1);

    // ---- Test: inheritance - static rand var declared in base class,
    // accessed via a derived-class instance.
    d1 = new;
    d2 = new;

    `checkd(d1.base_sx.rand_mode(), 1);

    // Randomize first so base_sx satisfies its constraint, then disable it.
    rok = d1.randomize();
    `checkd(rok, 1);
    if (Base::base_sx == 0) $stop;

    d1.base_sx.rand_mode(0);
    `checkd(d1.base_sx.rand_mode(), 0);
    `checkd(d2.base_sx.rand_mode(), 0);  // Shared via base class

    // Derived class member dy is non-static, independent.
    `checkd(d1.der_dy.rand_mode(), 1);
    `checkd(d2.der_dy.rand_mode(), 1);

    saved_base_sx = Base::base_sx;
    repeat (20) begin
      rok = d1.randomize();
      `checkd(rok, 1);
      `checkd(Base::base_sx, saved_base_sx);  // disabled - unchanged
      if (d1.der_dy == 0) $stop;
      if (d1.base_dy == 0) $stop;
    end

    // ---- Test: class-level rand_mode(N) on a class with ONLY static rand members.
    so1 = new;
    so2 = new;
    `checkd(so1.sa.rand_mode(), 1);
    `checkd(so1.sb.rand_mode(), 1);
    so1.rand_mode(0);  // must not crash
    `checkd(so1.sa.rand_mode(), 0);
    `checkd(so1.sb.rand_mode(), 0);
    `checkd(so2.sa.rand_mode(), 0);  // shared
    `checkd(so2.sb.rand_mode(), 0);  // shared
    so2.rand_mode(1);
    `checkd(so1.sa.rand_mode(), 1);
    `checkd(so1.sb.rand_mode(), 1);

    // ---- Test: inline obj.randomize(static_var) save/restore.
    // The inline form must route through the static rand_mode array, not
    // the per-instance one (whose index space is different / smaller).
    s1.sx.rand_mode(1);
    s1.dy.rand_mode(1);
    repeat (10) begin
      rok = s1.randomize(sx);  // only sx is randomized, dy frozen
      `checkd(rok, 1);
      `check_range(Simple::sx, 1, 11);
    end
    // After the inline call, s1.sx.rand_mode() must be back to 1
    // (the save/restore restores the static array).
    `checkd(s1.sx.rand_mode(), 1);
    `checkd(s2.sx.rand_mode(), 1);  // shared - also 1

    // ---- Test: Base AND Derived each declare own static rand var.
    // Derived's static array must be sized to fit BOTH base_s and der_s
    // even though super.new() runs Base's init first.
    ds1 = new;
    ds2 = new;
    `checkd(ds1.base_s.rand_mode(), 1);
    `checkd(ds1.der_s.rand_mode(), 1);
    rok = ds1.randomize();
    `checkd(rok, 1);
    if (BaseS::base_s == 0) $stop;
    if (DerivedS::der_s == 0) $stop;

    // Disable both via per-member call
    ds1.base_s.rand_mode(0);
    ds1.der_s.rand_mode(0);
    `checkd(ds2.base_s.rand_mode(), 0);  // shared
    `checkd(ds2.der_s.rand_mode(), 0);  // shared
    saved_base_s = BaseS::base_s;
    saved_der_s = DerivedS::der_s;
    repeat (10) begin
      rok = ds1.randomize();
      `checkd(rok, 1);
      `checkd(BaseS::base_s, saved_base_s);
      `checkd(DerivedS::der_s, saved_der_s);
    end

    // Construct a standalone BaseS AFTER DerivedS already initialized the
    // static array; BaseS init must see size != 0 and skip without
    // overwriting Derived's prior rand_mode(0) state.
    bs1 = new;
    `checkd(bs1.base_s.rand_mode(), 0);  // still disabled

    // ---- Test: two static rand vars in Base; Derived must accumulate inherited indices.
    dt1 = new;
    `checkd(dt1.base2_a.rand_mode(), 1);
    `checkd(dt1.base2_b.rand_mode(), 1);
    rok = dt1.randomize();
    `checkd(rok, 1);
    if (BaseTwo::base2_a == 0) $stop;
    if (BaseTwo::base2_b == 0) $stop;
    // Disable second static var to prove its index is reachable in the array.
    dt1.base2_b.rand_mode(0);
    `checkd(dt1.base2_b.rand_mode(), 0);
    `checkd(dt1.base2_a.rand_mode(), 1);  // first still enabled
    saved_base2_b = BaseTwo::base2_b;
    repeat (10) begin
      rok = dt1.randomize();
      `checkd(rok, 1);
      `checkd(BaseTwo::base2_b, saved_base2_b);  // disabled - unchanged
      if (BaseTwo::base2_a == 0) $stop;  // still randomizing
    end

    // ---- Test: inline randomize-with on class with static rand and no class-level constraints.
    snc1 = new;
    snc1.snc_s.rand_mode(1);  // ensure static rand-mode array exists
    repeat (10) begin
      rok = snc1.randomize() with {
        snc_d > 5;
        snc_d < 13;
      };
      `checkd(rok, 1);
      `check_range(snc1.snc_d, 6, 12);
    end

    // ---- Test: static rand_mode is shared through nested class handles.
    o1 = new;
    o2 = new;
    `checkd(o1.s.sx.rand_mode(), 1);
    `checkd(o2.s.sx.rand_mode(), 1);
    Simple::sx = 0;
    rok = o1.randomize();
    `checkd(rok, 1);
    `check_range(Simple::sx, 1, 11);
    `check_range(o1.s.dy, 101, 199);

    `check_rand(o1, o1.s.sx);
    `check_rand(o1, o1.s.dy);

    o1.s.sx.rand_mode(0);
    `checkd(o2.s.sx.rand_mode(), 0);
    `checkd(s1.sx.rand_mode(), 0);
    o1.s.dy.rand_mode(0);
    `checkd(o2.s.dy.rand_mode(), 1);
    saved_sx = Simple::sx;
    saved_dy = o1.s.dy;
    repeat (20) begin
      rok = o1.randomize();
      `checkd(rok, 1);
      `checkd(o1.s.dy, saved_dy);
      o2.s.dy = 0;
      rok = o2.randomize();
      `checkd(rok, 1);
      `checkd(Simple::sx, saved_sx);
      `check_range(o2.s.dy, 101, 199);
    end

    `check_rand(o2, o2.s.dy);
    `checkd(Simple::sx, saved_sx);

    o2.s.sx.rand_mode(1);
    `checkd(o1.s.sx.rand_mode(), 1);
    `checkd(s1.sx.rand_mode(), 1);
    Simple::sx = 0;
    rok = o1.randomize();
    `checkd(rok, 1);
    `check_range(Simple::sx, 1, 11);
    `checkd(o1.s.dy, saved_dy);

    `check_rand(o1, o1.s.sx);
    `checkd(o1.s.dy, saved_dy);

    // ---- Test: rand_mode of a static rand var of a rand member is honored by the holder
    begin
      automatic ModeHolder mh = new;
      automatic ModeStaticHolder mk = new;
      ModeCfg::g = 11;
      mh.s.g.rand_mode(0);
      repeat (20) begin
        rok = mh.randomize();
        `checkd(rok, 1);
        `checkd(ModeCfg::g, 11);
      end
      mh.s.g.rand_mode(1);
      ModeStaticHolder::k.rand_mode(0);
      ModeCfg::g = 0;
      ModeStaticHolder::k = 5;
      repeat (20) begin
        rok = mk.randomize();
        `checkd(rok, 1);
        `checkd(ModeCfg::g != 0, 1);
        `checkd(ModeStaticHolder::k, 5);
      end
    end

    begin : frozen_static_array
      automatic StaticLookup lookup1 = new;
      automatic StaticLookup lookup2 = new;
      StaticLookup::entries = '{3, 9};
      StaticLookup::dyn_entries = '{1, 2};
      StaticLookup::queue_entries = '{4, 5};
      StaticLookup::assoc_entries = '{0: 6, 1: 7};
      lookup1.entries.rand_mode(0);
      lookup1.dyn_entries.rand_mode(0);
      lookup1.queue_entries.rand_mode(0);
      lookup1.assoc_entries.rand_mode(0);
      lookup2.index = 1;
      rok = lookup2.randomize();
      `checkd(rok, 1);
      `checkd(lookup2.selected, 9);
      `checkd(lookup2.dyn_selected, 2);
      `checkd(lookup2.queue_selected, 5);
      `checkd(lookup2.assoc_selected, 7);
      `checkd(lookup2.left[1], 3);
      `checkd(lookup2.right[1], 9);

      StaticLookup::entries[0] = 4;
      rok = lookup2.randomize();
      `checkd(rok, 0);
      `checkd(lookup1.entries[0], 4);
      `checkd(lookup1.entries[1], 9);

      lookup2.entries.rand_mode(1);
      rok = lookup1.randomize();
      `checkd(rok, 1);
      `checkd(lookup1.selected, 3);
      `checkd(lookup1.dyn_selected, 1);
      `checkd(lookup1.queue_selected, 4);
      `checkd(lookup1.assoc_selected, 6);
      `checkd(lookup1.left[1], 9);
      `checkd(lookup1.right[1], 3);
      `checkd(lookup2.entries[0], 3);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
