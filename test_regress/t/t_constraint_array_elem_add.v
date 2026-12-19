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

// Constrained array elements added, removed or replaced after new()

typedef struct {rand bit [7:0] f;} struct_t;

class MinMax;
  rand int unsigned mn[string];
  rand int unsigned mx[string];
  constraint c {foreach (mn[s]) mx[s] >= mn[s];}
endclass

class Assoc;
  rand int unsigned m[string];
  constraint c {foreach (m[k]) m[k] inside {[10 : 13]};}
endclass

class AssocDerived extends Assoc;
  rand int z;
  constraint d {z == 3;}
endclass

class Assoc2D;
  rand int unsigned m[string][int];
  constraint c {foreach (m[a, b]) m[a][b] inside {[10 : 13]};}
endclass

class AssocConstIndex;
  rand bit [7:0] m[int];
  constraint c {m[5] == 77;}
endclass

class AssocOfQueue;
  rand int unsigned m[string][$];
  constraint c {foreach (m[a, b]) m[a][b] inside {[10 : 13]};}
endclass

class AssocOfStruct;
  rand struct_t m[int];
  constraint c {foreach (m[k]) m[k].f inside {[10 : 13]};}
endclass

class QueueOfStruct;
  rand struct_t q[$];
  constraint c {foreach (q[i]) q[i].f inside {[10 : 13]};}
endclass

class FixedOfAssoc;
  rand int unsigned m[2][string];
  constraint c {foreach (m[a, b]) m[a][b] inside {[10 : 13]};}
endclass

class FixedOfQueue;
  rand int unsigned q[2][$];
  constraint c {foreach (q[a, b]) q[a][b] inside {[10 : 13]};}
endclass

class UniqueQueue;
  rand bit [1:0] q[$];
  constraint c {unique {q};}
endclass

class UniqueAssoc;
  rand bit [1:0] m[string];
  constraint c {unique {m};}
endclass

// Names that differ only in digits at the end
class SimilarNames;
  rand int unsigned m[$];
  rand int unsigned m1[$];
  constraint c {
    foreach (m[i]) m[i] inside {[10 : 13]};
    foreach (m1[i]) m1[i] inside {[20 : 23]};
  }
endclass

class PreRandomize;
  rand int unsigned q[$];
  constraint c {foreach (q[i]) q[i] inside {[10 : 13]};}
  function void pre_randomize();
    q.push_back(0);
  endfunction
endclass

class SumQueue;
  rand bit [7:0] q[$];
  constraint c {q.sum() == 100;}
endclass

module t;
  int randomize_result;

  task automatic test_min_max;
    MinMax o = new;
    int changed = 0;
    o.mn["A"] = 30;
    o.mx["A"] = 20;
    repeat (10) begin
      randomize_result = o.randomize();
      `checkd(randomize_result, 1);
      if (o.mx["A"] < o.mn["A"]) $stop;
      if (o.mn["A"] != 30) ++changed;
    end
    if (changed == 0) $stop;
  endtask

  task automatic test_assoc;
    Assoc o = new;
    AssocDerived d = new;
    o.m["x"] = 0;
    randomize_result = o.randomize();
    `checkd(randomize_result, 1);
    `check_range(o.m["x"], 10, 13);
    o.m.delete("x");
    o.m["yy"] = 0;
    o.m["z"] = 0;
    randomize_result = o.randomize();
    `checkd(randomize_result, 1);
    `checkd(o.m.num(), 2);
    `check_range(o.m["yy"], 10, 13);
    `check_range(o.m["z"], 10, 13);
    o.m.delete();
    randomize_result = o.randomize();
    `checkd(randomize_result, 1);
    `checkd(o.m.num(), 0);
    d.m["x"] = 0;
    randomize_result = d.randomize();
    `checkd(randomize_result, 1);
    `check_range(d.m["x"], 10, 13);
    `checkd(d.z, 3);
  endtask

  task automatic test_nested;
    Assoc2D a2 = new;
    AssocOfQueue aq = new;
    FixedOfAssoc fa = new;
    FixedOfQueue fq = new;
    a2.m["x"][3] = 0;
    randomize_result = a2.randomize();
    `checkd(randomize_result, 1);
    `check_range(a2.m["x"][3], 10, 13);
    aq.m["x"].push_back(0);
    randomize_result = aq.randomize();
    `checkd(randomize_result, 1);
    `check_range(aq.m["x"][0], 10, 13);
    fa.m[1]["x"] = 0;
    randomize_result = fa.randomize();
    `checkd(randomize_result, 1);
    `check_range(fa.m[1]["x"], 10, 13);
    fq.q[1].push_back(0);
    randomize_result = fq.randomize();
    `checkd(randomize_result, 1);
    `check_range(fq.q[1][0], 10, 13);
  endtask

  // Replace a key by one sorting on the other side of the constrained key
  task automatic test_replaced_key;
    AssocConstIndex o = new;
    o.m[5] = 0;
    repeat (10) begin
      o.m.delete(1);
      o.m[9] = 0;
      repeat (3) begin
        randomize_result = o.randomize();
        `checkd(randomize_result, 1);
        `checkd(o.m[5], 77);
      end
      o.m.delete(9);
      o.m[1] = 0;
      repeat (3) begin
        randomize_result = o.randomize();
        `checkd(randomize_result, 1);
        `checkd(o.m[5], 77);
      end
    end
  endtask

  task automatic test_struct;
    AssocOfStruct a = new;
    QueueOfStruct q = new;
    int other[int];
    for (int i = 0; i < 10; ++i) begin
      a.m[3].f = 0;
      q.q.push_back('{f: 0});
      randomize_result = a.randomize();
      `checkd(randomize_result, 1);
      `check_range(a.m[3].f, 10, 13);
      randomize_result = q.randomize();
      `checkd(randomize_result, 1);
      `check_range(q.q[0].f, 10, 13);
      a.m.delete(3);
      q.q.delete();
      other[i] = i;  // May reuse memory of the deleted element
    end
    randomize_result = a.randomize();
    `checkd(randomize_result, 1);
    randomize_result = q.randomize();
    `checkd(randomize_result, 1);
    foreach (other[i]) `checkd(other[i], i);
  endtask

  task automatic test_similar_names;
    SimilarNames o = new;
    repeat (12) begin
      o.m.push_back(0);
      o.m1.push_back(0);
      randomize_result = o.randomize();
      `checkd(randomize_result, 1);
      foreach (o.m[i]) `check_range(o.m[i], 10, 13);
      foreach (o.m1[i]) `check_range(o.m1[i], 20, 23);
    end
  endtask

  task automatic test_pre_randomize;
    PreRandomize o = new;
    for (int i = 1; i <= 4; ++i) begin
      if (i % 2 == 1) randomize_result = o.randomize();
      else randomize_result = o.randomize() with {1;};
      `checkd(randomize_result, 1);
      `checkd(o.q.size(), i);
      foreach (o.q[j]) `check_range(o.q[j], 10, 13);
    end
  endtask

  task automatic test_unique_sum;
    UniqueQueue u = new;
    UniqueAssoc a = new;
    SumQueue s = new;
    bit [3:0] seen = 0;
    repeat (4) u.q.push_back(0);
    randomize_result = u.randomize();
    `checkd(randomize_result, 1);
    foreach (u.q[i]) seen[u.q[i]] = 1;
    `checkd(seen, 4'b1111);
    a.m["a"] = 0;
    a.m["b"] = 0;
    a.m["c"] = 0;
    a.m["d"] = 0;
    randomize_result = a.randomize();
    `checkd(randomize_result, 1);
    seen = 0;
    foreach (a.m[k]) seen[a.m[k]] = 1;
    `checkd(seen, 4'b1111);
    repeat (3) s.q.push_back(0);
    randomize_result = s.randomize();
    `checkd(randomize_result, 1);
    `checkd(s.q.sum(), 8'd100);
  endtask

  initial begin
    test_min_max();
    test_assoc();
    test_nested();
    test_similar_names();
    test_pre_randomize();
    test_replaced_key();
    test_struct();
    test_unique_sum();
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
