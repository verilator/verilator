// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0


// verilog_format: off
`define check_rand(cl, field, cond) \
begin \
   automatic longint prev_result; \
   automatic int ok = 0; \
   if (!bit'(cl.randomize())) $stop; \
   prev_result = longint'(field); \
   if (!(cond)) $stop; \
   repeat(20) begin \
      longint result; \
      if (!bit'(cl.randomize())) $stop; \
      result = longint'(field); \
      if (!(cond)) $stop; \
      if (result != prev_result) ok = 1; \
      prev_result = result; \
   end \
   if (ok != 1) $stop; \
end
// verilog_format: on

class Base;
  typedef struct {
    rand bit [6:0] lo;
    rand bit [8:0] hi;
  } pair_t;

  rand bit [1:0] x;
  rand bit [1:0] y;
  rand pair_t pair;
  rand bit [6:0] fixed_arr[3];
  rand pair_t pair_fixed_arr[3];
  rand int queue[$];
  rand pair_t pair_queue[$];
  rand int assoc[string];
  rand pair_t pair_assoc[string];

  rand static bit [5:0] stat_int;

  function new();
    queue = '{1, 1};
    pair_queue = '{'{default: 0}, '{default: 0}};
    assoc["a"] = 0;
    assoc["b"] = 0;
    pair_assoc["a"] = '{default: 0};
    pair_assoc["b"] = '{default: 0};
  endfunction

  constraint constr1 {
    x != 0;
    stat_int % 5 == 1;
    pair.lo != 0;
    pair.hi != 0;
    foreach (fixed_arr[i]) fixed_arr[i] != 0;
    foreach (pair_fixed_arr[i]) {pair_fixed_arr[i].lo != 0;}
    queue.size() inside {[3 : 5]};
    unique {queue};
    foreach (pair_queue[i]) {pair_queue[i].lo != 0;}
    foreach (assoc[key]) {assoc[key] inside {[50 : 70]};}
    foreach (pair_assoc[key]) {pair_assoc[key].hi != 0;}
  }
endclass

class Derv extends Base;
  rand int z;
  constraint constr2 {
    x != 1;
    y % 2 == 1;
    z == 1;
  }
endclass

class Derv2 extends Derv;
endclass


class Goal;
  typedef struct {rand bit [6:0] f;} goal_t;
  rand goal_t s;
  rand bit [6:0] y;
  bit [6:0] goal;
  constraint c_goal {
    s.f == goal;
    y == s.f;
  }
endclass

class GoalArr;
  typedef struct {
    rand bit [6:0] f;
    rand bit [6:0] a[2];
  } mixed_t;
  rand mixed_t sa;
  rand bit [6:0] q[$];
  rand bit [6:0] m[int];
  rand bit [6:0] fa[3];
  rand bit [6:0] da[];
  constraint c_arr {
    foreach (q[i]) q[i] < 7'd10;
    foreach (m[k]) m[k] < 7'd10;
    foreach (fa[i]) fa[i] < 7'd10;
    foreach (da[i]) da[i] < 7'd10;
    sa.f < 7'd10;
    foreach (sa.a[i]) sa.a[i] < 7'd10;
  }
endclass

class ShadowB;
  typedef struct {rand bit [6:0] f;} sh_t;
  rand sh_t s;
  constraint c_b {s.f == 7'd3;}
endclass

class ShadowD extends ShadowB;
  rand sh_t s;
  constraint c_d {s.f < 7'd50;}
endclass

class ShadowArrB;
  typedef struct {rand bit [3:0] f[2];} arr_t;
  rand arr_t s;
  constraint c_b {s.f[0] == 4'd3;}
endclass

class ShadowArrD extends ShadowArrB;
  typedef struct {
    rand bit [3:0] f;
    rand bit [3:0] g;
  } scal_t;
  rand scal_t s;
  constraint c_d {s.g == 4'd5;}
endclass

typedef struct {rand bit [6:0] x;} stat_t;

class StaticB;
  static rand stat_t h;
  constraint c_b {h.x == 7'd3;}
endclass

class StaticD extends StaticB;
  rand stat_t h;
  constraint c_d {h.x < 7'd100;}
endclass

typedef struct {rand bit [6:0] f;} twin_t;

// A copy taken in the constructor, before the constructor registers the members
class Twin;
  rand bit [6:0] x;
  rand bit [6:0] u;
  rand twin_t s;
  rand bit [6:0] arr[3];
  int g;
  Twin twin;
  constraint c {
    x == 7'(g);
    s.f == x + 7'd1;
    arr[1] == x;
  }
  function new(bit mk = 1);
    if (mk) twin = new this;
  endfunction
endclass

class TwinB;
  rand bit [6:0] x;
  constraint c_b {x == 7'd5;}
endclass

class TwinD extends TwinB;
  rand bit [6:0] y;
  int g;
  TwinD twin;
  constraint c_d {y == 7'(g);}
  function new(bit mk = 1);
    super.new();
    if (mk) twin = new this;
  endfunction
endclass

class LateCopy;
  rand bit [14:0] m[int];
  rand bit [2:0] q[$];
  rand bit [3:0] fa[3];
  rand bit [6:0] x;
  constraint c {
    foreach (m[k]) m[k] == 15'(k) + 15'(x);
    unique {q};
    fa.sum() with (int'(item)) == 20;
  }
  function bit ok();
    foreach (m[k]) if (m[k] != 15'(k) + 15'(x)) return 0;
    foreach (q[i]) foreach (q[j]) if (i != j && q[i] == q[j]) return 0;
    return fa[0] + fa[1] + fa[2] == 20;
  endfunction
endclass

class Empty;
endclass

class ClsRandC extends Empty;
  randc bit [3:0] x;
endclass

module t;
  Base copied;
  Base base_for_copy;
  Derv derv;
  Derv2 derv2;

  task test;
    `check_rand(copied, copied.x, copied.x > 1 && derv.x == 0);
    `check_rand(copied, copied.stat_int,
                copied.stat_int % 5 == 1 && copied.stat_int == derv.stat_int);
    `check_rand(copied, copied.y, copied.y % 2 == 1 && derv.y == 0);
    `check_rand(copied, copied.pair.lo, copied.pair.lo != 0 && derv.pair.lo == 0);
    `check_rand(copied, copied.fixed_arr[1], copied.fixed_arr[1] != 0 && derv.fixed_arr[1] == 0);
    `check_rand(copied, copied.pair_fixed_arr[2].lo,
                copied.pair_fixed_arr[2].lo != 0 && derv.pair_fixed_arr[2].lo == 0);
    `check_rand(copied, copied.queue.size(),
                copied.queue.size() inside {[3 : 5]} && derv.queue.size() == 2);
    foreach (copied.queue[i]) begin
      foreach (copied.queue[j]) begin
        if (i != j && copied.queue[i] == copied.queue[j]) $stop;
      end
    end
    if (derv.queue[0] != 1 || derv.queue[1] != 1) $stop;
    `check_rand(copied, copied.pair_queue[1].lo,
                copied.pair_queue[1].lo != 0 && derv.pair_queue[1].lo == 0);
    `check_rand(copied, copied.assoc["a"],
                copied.assoc["a"] >= 50 && copied.assoc["a"] <= 70 && derv.assoc["a"] == 0);
    `check_rand(copied, copied.pair_assoc["a"].hi,
                copied.pair_assoc["a"].hi != 0 && derv.pair_assoc["a"].hi == 0);
  endtask

  initial begin
    ClsRandC cr1, cr2;
    Empty empty1, empty2;
    Goal src, cp;
    GoalArr asrc, acp;
    ShadowD sd, sd2;
    ShadowB sb;
    ShadowArrD sad, sad2;
    ShadowArrB sab;
    StaticD td, td2;
    bit [15:0] visited;

    derv = new;
    base_for_copy = derv;
    copied = new base_for_copy;
    test();

    derv2 = new;
    derv = derv2;
    base_for_copy = derv;
    copied = new base_for_copy;
    test();

    if (derv.z != 0) $stop;
    $cast(derv, copied);
    void'(derv.randomize());
    if (derv.z != 1) $stop;

    cr1 = new;
    repeat (8) begin
      cr1.randomize();
      visited[cr1.x] = 1;
    end
    empty1 = cr1;
    empty2 = new empty1;
    $cast(cr2, empty2);
    repeat (8) begin
      cr2.randomize();
      if (visited[cr2.x]) $stop;
      visited[cr2.x] = 1;
    end

    src = new;
    src.goal = 11;
    if (src.randomize() != 1) $stop;
    src.y.rand_mode(0);
    cp = new src;
    if (cp.y.rand_mode() != 0) $stop;
    cp.y.rand_mode(1);
    cp.goal = 37;
    if (cp.randomize() != 1) $stop;
    if (cp.s.f != 37 || cp.y != 37 || src.s.f != 11 || src.y != 11) $stop;
    cp.s.f = 36;
    if (cp.randomize(null) != 0) $stop;
    cp.s.f = 37;
    if (cp.randomize(null) != 1) $stop;
    if (src.randomize(null) != 1) $stop;
    cp.goal = 50;
    if (cp.randomize() with {y > 7'd40;} != 1) $stop;
    if (cp.s.f != 50 || cp.y != 50 || src.s.f != 11 || src.y != 11) $stop;
    src = new;
    src.goal = 5;
    cp = new src;
    if (cp.randomize() != 1 || cp.s.f != 5 || src.s.f != 0) $stop;
    asrc = new;
    if (asrc.randomize() != 1) $stop;
    asrc.q.push_back(7'd50);
    asrc.m[3] = 7'd50;
    asrc.fa[2] = 7'd50;
    asrc.da = new[1];
    asrc.da[0] = 7'd50;
    asrc.sa.f = 7'd50;
    asrc.sa.a[1] = 7'd50;
    acp = new asrc;
    if (acp.q.size() != 1 || acp.q[0] != 50 || acp.m[3] != 50) $stop;
    if (acp.fa[2] != 50 || acp.da.size() != 1 || acp.da[0] != 50) $stop;
    if (acp.randomize() != 1 || acp.q[0] >= 10 || acp.m[3] >= 10) $stop;
    if (acp.fa[2] >= 10 || acp.da[0] >= 10 || acp.sa.f >= 10 || acp.sa.a[1] >= 10) $stop;
    if (asrc.sa.f != 50 || asrc.sa.a[1] != 50) $stop;
    if (asrc.q[0] != 50 || asrc.m[3] != 50 || asrc.fa[2] != 50 || asrc.da[0] != 50) $stop;

    sd = new;
    if (sd.randomize() != 1) $stop;
    sd2 = new sd;
    sb = sd2;
    if (sd2.randomize(null) != 1 || sb.s.f != 3) $stop;
    if (sd2.randomize() != 1 || sb.s.f != 3 || sd2.s.f >= 50) $stop;
    sad = new;
    if (sad.randomize() != 1) $stop;
    sad2 = new sad;
    sab = sad2;
    sab.s.f[0] = 4'd0;
    if (sad2.randomize() != 1 || sab.s.f[0] != 3 || sad2.s.g != 5) $stop;
    begin
      automatic Twin tw = new;
      automatic TwinD twd = new;
      automatic bit varied = 0;
      tw.twin.g = 20;
      repeat (5) begin
        if (tw.twin.randomize() != 1) $stop;
        if (tw.twin.x != 20 || tw.twin.s.f != 21 || tw.twin.arr[1] != 20) $stop;
        if (tw.x != 0 || tw.s.f != 0 || tw.u != 0) $stop;
        if (tw.twin.u != 0) varied = 1;
      end
      if (!varied) $stop;
      tw.g = 30;
      if (tw.randomize() != 1 || tw.x != 30 || tw.twin.x != 20 || tw.twin.s.f != 21) $stop;
      twd.twin.g = 40;
      if (twd.twin.randomize() != 1 || twd.twin.x != 5 || twd.twin.y != 40) $stop;
      if (twd.x != 0 || twd.y != 0) $stop;
    end
    begin
      automatic LateCopy la = new;
      automatic LateCopy lb;
      la.m[-5] = 0;
      la.m[7] = 0;
      la.q = '{0, 0};
      if (la.randomize() != 1 || !la.ok()) $stop;
      lb = new la;
      lb.m[33] = 0;
      lb.q.push_back(0);
      la.m.delete(7);
      la.m[-9] = 1;
      repeat (5) begin
        if (la.randomize() != 1 || !la.ok()) $stop;
        if (lb.randomize() != 1 || !lb.ok()) $stop;
      end
      if (la.m.num() != 2 || !la.m.exists(-9) || la.m.exists(7)) $stop;
      if (lb.m.num() != 3 || !lb.m.exists(7) || !lb.m.exists(33) || lb.q.size() != 3) $stop;
    end
    td = new;
    if (td.randomize() != 1) $stop;
    td2 = new td;
    StaticB::h.x = 7'd0;
    if (td2.randomize() != 1 || StaticB::h.x != 3 || td2.h.x >= 100) $stop;

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
