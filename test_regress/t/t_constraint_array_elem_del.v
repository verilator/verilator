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

// Constrained array elements deleted between new() and randomize() calls

typedef struct {rand bit [7:0] f;} struct_t;

class Assoc;
  rand int unsigned m[string];
  constraint c {foreach (m[k]) m[k] inside {[10 : 13]};}
  function new();
    m["del"] = 0;
    m["keep"] = 0;
  endfunction
endclass

class AssocOfStruct;
  rand struct_t m[string];
  constraint c {foreach (m[k]) m[k].f inside {[10 : 13]};}
  function new();
    m["del"].f = 0;
    m["keep"].f = 0;
  endfunction
endclass

// Large, so that a queue frees the memory of deleted elements
typedef struct {
  rand bit [7:0] f;
  bit [1023:0] pad;
} large_t;

class FixedOfQueue;
  rand large_t q[2][$];
  constraint c {foreach (q[i, j]) q[i][j].f inside {[10 : 13]};}
endclass

class Inner;
  rand large_t q[$];
  rand large_t m[int];
endclass

class Outer;
  rand Inner h;
  constraint c {
    foreach (h.q[i]) h.q[i].f inside {[10 : 13]};
    foreach (h.m[i]) h.m[i].f inside {[10 : 13]};
  }
  function new();
    h = new;
  endfunction
endclass

// Elements deleted by randomize() itself
class Shrink;
  rand large_t q[$];
  rand large_t d[];
  rand int y;
  constraint c {
    q.size() == 3;
    d.size() == 2;
    foreach (q[i]) q[i].f inside {[10 : 13]};
    foreach (d[i]) d[i].f inside {[10 : 13]};
  }
endclass

module t;
  int randomize_result;
  initial begin
    automatic Assoc a = new;
    automatic AssocOfStruct s = new;
    automatic FixedOfQueue f = new;
    automatic Shrink k = new;
    automatic Outer o = new;

    // Elements from new()
    a.m.delete("del");
    randomize_result = a.randomize();
    `checkd(randomize_result, 1);
    `checkd(a.m.num(), 1);
    `check_range(a.m["keep"], 10, 13);
    s.m.delete("del");
    randomize_result = s.randomize();
    `checkd(randomize_result, 1);
    `checkd(s.m.num(), 1);
    `check_range(s.m["keep"].f, 10, 13);

    // Elements already randomized
    a.m.delete("keep");
    randomize_result = a.randomize();
    `checkd(randomize_result, 1);
    `checkd(a.m.num(), 0);
    s.m.delete("keep");
    randomize_result = s.randomize();
    `checkd(randomize_result, 1);
    `checkd(s.m.num(), 0);

    repeat (40) f.q[1].push_back('{f: 0, pad: 0});
    randomize_result = f.randomize();
    `checkd(randomize_result, 1);
    `check_range(f.q[1][39].f, 10, 13);
    f.q[1].delete();
    randomize_result = f.randomize();
    `checkd(randomize_result, 1);
    repeat (2) f.q[1].push_back('{f: 0, pad: 0});
    randomize_result = f.randomize();
    `checkd(randomize_result, 1);
    `check_range(f.q[1][1].f, 10, 13);

    // Arrays of another object
    repeat (40) o.h.q.push_back('{f: 0, pad: 0});
    o.h.m[7].f = 0;
    randomize_result = o.randomize();
    `checkd(randomize_result, 1);
    `check_range(o.h.q[39].f, 10, 13);
    `check_range(o.h.m[7].f, 10, 13);
    o.h.q.delete();
    o.h.m.delete();
    randomize_result = o.randomize();
    `checkd(randomize_result, 1);
    randomize_result = o.randomize() with {1;};
    `checkd(randomize_result, 1);

    for (int i = 0; i < 4; ++i) begin
      repeat (40) k.q.push_back('{f: 0, pad: 0});
      k.d = new[40];
      if (i % 2 == 0) randomize_result = k.randomize();
      else randomize_result = k.randomize() with {y == 7;};
      `checkd(randomize_result, 1);
      `checkd(k.q.size(), 3);
      `checkd(k.d.size(), 2);
      `check_range(k.q[2].f, 10, 13);
      `check_range(k.d[1].f, 10, 13);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
