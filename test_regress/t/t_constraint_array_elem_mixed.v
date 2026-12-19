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

// Constrained arrays with other features that depend on their elements or size

typedef struct {rand bit [7:0] f;} struct_t;

class UniqueSize;
  rand bit [1:0] q[$];
  constraint c {
    unique {q};
    q.size() == 4;
  }
endclass

class FrozenStruct;
  rand struct_t q[$];
  rand int y;
  constraint c {
    q.size() == 3;
    foreach (q[i]) q[i].f inside {[10 : 13]};
  }
endclass

class RandcAssoc;
  randc bit [1:0] c;
  rand bit [7:0] m[int];
  constraint k {
    c >= 0;
    m[5] == 77;
  }
endclass

class RandcStruct;
  randc bit [1:0] c;
  rand struct_t m[int];
  constraint k {
    c >= 0;
    m[5].f < 50;
  }
endclass

class RandcUnique;
  randc bit [1:0] c;
  rand bit [3:0] m[int];
  constraint k {
    c >= 0;
    unique {m};
  }
endclass

// The size depends on an array that is not resized, and must be unique
class UniqueSetsSize;
  rand bit [2:0] u[3];
  rand int unsigned q[$];
  constraint c {
    unique {u};
    foreach (u[i]) u[i] < 3;
    q.size() == 32'(u[0]) + 32'(u[1]) + 32'(u[2]);
    foreach (q[i]) q[i] < 9;
  }
endclass

// Same, but the unique array has a size constraint
class UniqueQueueSetsSize;
  rand bit [7:0] u[$];
  rand bit [7:0] d[];
  rand int unsigned q[$];
  rand int unsigned r[$];
  constraint c {
    u.size() == 3;
    d.size() == 3;
    unique {u};
    unique {d};
    foreach (u[i]) u[i] < 3;
    foreach (d[i]) d[i] < 3;
    q.size() == 32'(u[0]) + 32'(u[1]) + 32'(u[2]);
    r.size() == 32'(d[0]) + 32'(d[1]) + 32'(d[2]);
  }
endclass

class StaticUnique;
  static rand bit [3:0] fixed[3];
  static rand bit [3:0] q[$];
  rand int z;
  constraint c {
    unique {fixed};
    unique {q};
    z == 1;
  }
endclass

module t;
  int randomize_result;

  // More elements before the call than there are unique values
  task automatic test_unique_size;
    UniqueSize o = new;
    bit [3:0] seen = 0;
    repeat (6) o.q.push_back(0);
    randomize_result = o.randomize();
    `checkd(randomize_result, 1);
    `checkd(o.q.size(), 4);
    foreach (o.q[i]) seen[o.q[i]] = 1;
    `checkd(seen, 4'b1111);
  endtask

  // rand_mode(0) also applies with inline constraints
  task automatic test_frozen;
    FrozenStruct o = new;
    randomize_result = o.randomize();
    `checkd(randomize_result, 1);
    foreach (o.q[i]) o.q[i].f = 11;
    o.q.rand_mode(0);
    repeat (5) begin
      randomize_result = o.randomize() with {y == 7;};
      `checkd(randomize_result, 1);
      `checkd(o.y, 7);
      `checkd(o.q.size(), 3);
      foreach (o.q[i]) `checkd(o.q[i].f, 11);
    end
  endtask

  // Changing the keys of an array does not restart the cycle of a randc variable
  task automatic test_randc;
    RandcAssoc o = new;
    o.m[5] = 0;
    o.m[1] = 0;
    repeat (6) begin
      bit [3:0] seen;
      seen = 0;
      repeat (4) begin
        randomize_result = o.randomize();
        `checkd(randomize_result, 1);
        `checkd(o.m[5], 77);
        seen[o.c] = 1;
        if (o.m.exists(1)) begin
          o.m.delete(1);
          o.m[9] = 0;
        end
        else begin
          o.m.delete(9);
          o.m[1] = 0;
        end
      end
      `checkd(seen, 4'b1111);
    end
  endtask

  task automatic test_randc_struct;
    RandcStruct o = new;
    o.m[5].f = 0;
    for (int i = 0; i < 6; ++i) begin
      bit [3:0] seen;
      seen = 0;
      for (int j = 0; j < 4; ++j) begin
        randomize_result = o.randomize();
        `checkd(randomize_result, 1);
        seen[o.c] = 1;
        o.m.delete(10 + j);
        o.m[11+j].f = 0;
      end
      `checkd(seen, 4'b1111);
    end
  endtask

  task automatic test_randc_unique;
    RandcUnique o = new;
    o.m[5] = 0;
    for (int i = 0; i < 6; ++i) begin
      bit [3:0] seen;
      seen = 0;
      for (int j = 0; j < 4; ++j) begin
        randomize_result = o.randomize();
        `checkd(randomize_result, 1);
        seen[o.c] = 1;
        o.m.delete(10 + j);
        o.m[11+j] = 0;
      end
      `checkd(seen, 4'b1111);
    end
  endtask

  task automatic test_unique_sets_size;
    UniqueSetsSize o = new;
    repeat (20) begin
      randomize_result = o.randomize();
      `checkd(randomize_result, 1);
      `checkd(o.q.size(), 3);
    end
  endtask

  task automatic test_unique_queue_sets_size;
    UniqueQueueSetsSize o = new;
    o.u = '{0, 0, 0};
    o.d = new[3];
    repeat (20) begin
      randomize_result = o.randomize();
      `checkd(randomize_result, 1);
      `checkd(o.q.size(), 3);
      `checkd(o.r.size(), 3);
    end
  endtask

  task automatic test_static_unique;
    StaticUnique o = new;
    StaticUnique::fixed = '{1, 2, 3};
    StaticUnique::q = '{4, 5, 6};
    o.fixed.rand_mode(0);
    o.q.rand_mode(0);
    repeat (5) begin
      randomize_result = o.randomize();
      `checkd(randomize_result, 1);
      for (int i = 0; i < 3; ++i) begin
        `checkd(StaticUnique::fixed[i], 4'(i + 1));
        `checkd(StaticUnique::q[i], 4'(i + 4));
      end
    end
  endtask

  initial begin
    test_randc_struct();
    test_randc_unique();
    test_unique_sets_size();
    test_unique_queue_sets_size();
    test_static_unique();
    test_unique_size();
    test_frozen();
    test_randc();
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
