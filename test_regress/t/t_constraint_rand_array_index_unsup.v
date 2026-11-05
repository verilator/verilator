// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// A random index into a non-random array the solver cannot select from: each constraint is
// ignored, so every call succeeds whether or not the constraint is turned on

typedef struct {
  bit [1:0] f;
  bit [1:0] g;
} pair_t;

class Item;
  bit [1:0] v;
endclass

class Unsupported;
  rand bit [1:0] c;
  rand bit [7:0] d;
  bit [1:0] assoc[int];
  bit [1:0] outer[4][2];
  pair_t pairs[4];
  bit [1:0] over[129];
  Item items[4];
  constraint assocIndex {assoc[int'(c)] == 1;}
  constraint outerIndex {outer[c][0] == 1;}
  constraint structElement {pairs[c].f == 1;}
  constraint overLimit {over[d] == 1;}
  constraint handleElement {items[c].v == 1;}
  function new;
    foreach (items[i]) items[i] = new;
  endfunction
endclass

module t;
  initial begin
    automatic Unsupported o = new;
    automatic int randomize_result;
    repeat (4) begin
      randomize_result = o.randomize();
      `checkd(randomize_result, 1);
    end
    o.constraint_mode(0);
    repeat (4) begin
      randomize_result = o.randomize();
      `checkd(randomize_result, 1);
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
