// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

class Inner;
  rand int x;
endclass

class Outer;
  rand Inner m;
  function Inner get();
    return m;
  endfunction
  // verilator lint_off NONSTD
  constraint c {
    get().x dist {
      5 := 9,
      10 := 1
    };
  }
  // verilator lint_on NONSTD
  function new();
    m = new;
  endfunction
endclass

module t;
  initial begin
    automatic Outer o = new;
    o.m.x = 10;
    if (o.randomize() != 1) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
