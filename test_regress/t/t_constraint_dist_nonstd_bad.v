// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Aditya Shevade
// SPDX-License-Identifier: CC0-1.0

// verilator lint_off NONSTD
class C;
  rand bit [3:0] r;
  int n = 2;
  string s = "a";
  chandle h;
  constraint c_real {n dist {2 := 0.5, 3 := 1};}  // <--- Error: weight not integral
  constraint c_string {n dist {2 := s};}  // <--- Error: weight not integral
  constraint c_chandle {n dist {2 := h};}  // <--- Error: weight not integral
endclass

module t;
  initial begin
    automatic C c = new;
    void'(c.randomize());
  end
endmodule
