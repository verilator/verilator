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

// Copy of an object whose constrained array got elements after new()

class Assoc;
  rand int unsigned m[string];
  constraint c {foreach (m[k]) m[k] inside {[10 : 13]};}
endclass

// Variables with the same name in a base and derived class
class SameNameBase;
  rand int x;
  constraint c_base {x != 5;}
  function int base_x();
    return x;
  endfunction
endclass

class SameNameDerived extends SameNameBase;
  rand int x;
  constraint c {x inside {[100 : 109]};}
endclass

module t;
  int randomize_result;
  initial begin
    automatic Assoc o = new;
    automatic Assoc copied;
    o.m["x"] = 0;
    copied = new o;
    copied.m["y"] = 0;
    randomize_result = copied.randomize();
    `checkd(randomize_result, 1);
    `check_range(copied.m["x"], 10, 13);
    `check_range(copied.m["y"], 10, 13);
    `checkd(o.m["x"], 0);
    `checkd(o.m.num(), 1);

    begin
      // A copy randomizes the same variables as the original
      automatic SameNameDerived d = new;
      automatic SameNameDerived dc;
      randomize_result = d.randomize();
      `checkd(randomize_result, 1);
      dc = new d;
      d.x = 0;
      dc.x = 0;
      repeat (3) begin
        randomize_result = d.randomize();
        `checkd(randomize_result, 1);
        randomize_result = dc.randomize();
        `checkd(randomize_result, 1);
        `checkd(dc.x != 0, d.x != 0);
        `checkd(dc.base_x() inside {[100 : 109]}, d.base_x() inside {[100 : 109]});
        `checkd(dc.x inside {[100 : 109]}, d.x inside {[100 : 109]});
      end
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
