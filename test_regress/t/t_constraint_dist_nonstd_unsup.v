// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Aditya Shevade
// SPDX-License-Identifier: CC0-1.0

// verilator lint_off NONSTD
class C;
  rand bit [3:0] r;
  real v = 0.5;
  bit en = 1;
  bit st;
  constraint c {v dist {[0.0 : 1.0] :/ 1};}  // <--- Unsupported
  constraint c_impl {en -> v dist {[0.0 : 1.0] :/ 1};}  // <--- Unsupported
  constraint c_or {st | 1'b0 dist {1'b1 := 1};}  // <--- Unsupported
endclass

module t;
  initial begin
    automatic C c = new;
    void'(c.randomize());
  end
endmodule
