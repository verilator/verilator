// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  event e;
  int x;
  string s;

  function int func_wait();
    x = repeat (2) @e 1;
    return 1;
  endfunction

  initial begin
    repeat (s) $display("loop");
    x = repeat (s) @e 1;
    x <= repeat (s) @e 1;
    x = func_wait();
  end
endmodule
