// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Qualcomm Technologies, Inc. and/or its subsidiaries.
// SPDX-License-Identifier: CC0-1.0

// Sampled expressions with an 'inside' of an impure operand, which needs a temporary

// verilog_format: off
`define stop $stop
`define checkr(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got=%f exp=%f\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Cls;
  int value;
  int calls;  // Side effect, so V3Width evaluates the 'inside' operand into a temporary

  function int next();
    ++calls;
    return value;
  endfunction

  covergroup cg;
    option.per_instance = 1;
    cp_expr: coverpoint (next() inside {3, 5}) {
      bins hit = {1};
    }
    cp_iff: coverpoint value iff (next() inside {3, 5}) {
      bins three = {3};
      bins four = {4};
    }
    cp_bin: coverpoint value {
      bins five = {5} iff (next() inside {5, 6});
    }
    cr: cross cp_iff, cp_bin iff (next() inside {5, 7});
  endgroup

  function new();
    cg = new;
  endfunction
endclass

module t;
  initial begin
    Cls c;
    c = new;
    c.value = 4;
    c.cg.sample();
    `checkr(c.cg.cp_expr.get_inst_coverage(), 0.0);
    `checkr(c.cg.cp_iff.get_inst_coverage(), 0.0);
    c.value = 3;
    c.cg.sample();
    `checkr(c.cg.cp_expr.get_inst_coverage(), 100.0);
    `checkr(c.cg.cp_iff.get_inst_coverage(), 50.0);
    `checkr(c.cg.cp_bin.get_inst_coverage(), 0.0);
    c.value = 5;
    c.cg.sample();
    `checkr(c.cg.cp_bin.get_inst_coverage(), 100.0);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
