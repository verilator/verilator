// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module sub (
    inout int io = 5
);
endmodule

class C;
  function void f();
    int x;
    x = super;
  endfunction
endclass

module t;
  int a;
  int x;

  sub s (a);

  initial
    randsequence (main)
      main: p(1);
      int p(int a): {x = a;};
    endsequence
endmodule
