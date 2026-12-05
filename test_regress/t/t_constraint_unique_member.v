// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Aditya Shevade
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// A 'unique' over a fixed-size array member of an unpacked struct that other constraints read
typedef struct {
  rand bit [1:0] lanes[4];
  rand bit [6:0] desc[3:1];
} lanes_t;

typedef struct {rand lanes_t in;} outer_t;

typedef struct {rand bit [14:0] v[31];} big_t;

class Lanes;
  rand lanes_t s;
  rand outer_t o;
  rand big_t b;
  constraint c_lanes {
    unique {s.lanes};
    s.lanes[0] != 2'd3;
  }
  constraint c_desc {
    unique {s.desc};
    s.desc[1] < 7'd100;
  }
  constraint c_nested {
    unique {o.in.lanes};
    o.in.lanes[3] == 2'd0;
  }
  constraint c_big {
    unique {b.v};
    b.v[0] == 15'd5;
  }
endclass

module t;
  function automatic bit distinct4(bit [1:0] v[4]);
    foreach (v[j]) foreach (v[k]) if (j != k && v[j] == v[k]) return 0;
    return 1;
  endfunction

  initial begin
    automatic Lanes l = new;
    automatic int ok;
    automatic bit big_distinct;
    repeat (5) begin
      ok = l.randomize();
      `checkd(ok, 1);
      `checkd(distinct4(l.s.lanes), 1);
      `checkd(l.s.lanes[0] != 2'd3, 1);
      `checkd(l.s.desc[1] != l.s.desc[2] && l.s.desc[1] != l.s.desc[3] && l.s.desc[2] != l.s.desc[3], 1);
      `checkd(distinct4(l.o.in.lanes), 1);
      `checkd(l.o.in.lanes[3], 2'd0);
      `checkd(l.b.v[0], 15'd5);
      big_distinct = 1;
      foreach (l.b.v[j]) foreach (l.b.v[k]) if (j < k && l.b.v[j] == l.b.v[k]) big_distinct = 0;
      `checkd(big_distinct, 1);
    end
    ok = l.randomize() with {s.lanes[0] == s.lanes[3];};
    `checkd(ok, 0);
    ok = l.randomize(s);
    `checkd(ok, 1);
    `checkd(distinct4(l.s.lanes), 1);
    // Frozen distinct lanes keep their values
    l.s.rand_mode(0);
    l.s.lanes = '{2'd0, 2'd1, 2'd2, 2'd3};
    ok = l.randomize();
    `checkd(ok, 1);
    `checkd(l.s.lanes[3], 2'd3);
    l.s.lanes = '{2'd0, 2'd1, 2'd1, 2'd3};
    ok = l.randomize();
    `checkd(ok, 0);
    l.s.rand_mode(1);
    ok = l.randomize(o);
    `checkd(ok, 0);
    // A disabled unique does not apply
    l.c_lanes.constraint_mode(0);
    ok = l.randomize() with {s.lanes[0] == s.lanes[1];};
    `checkd(ok, 1);
    `checkd(l.s.lanes[0], l.s.lanes[1]);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
