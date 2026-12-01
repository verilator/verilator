// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Vladimir Silyaev
// SPDX-License-Identifier: CC0-1.0

module t;
  int i;
  function int f();
    return 0;
  endfunction
  initial begin
    $dumpvars(1, i + 1);  // Not a name
    $dumpvars(1, t.f().x);  // Not a name before the dot
    $dumpvars(1, t.f());  // Not a name after the dot
    $dumpvars(1, t.f()[0]);  // Not a name before the index
  end
endmodule
