// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

function automatic integer test_func();
  $warning("function");
  return 0;
endfunction

module t_warn_suppression #(
    parameter unsigned A = test_func()
);
  $warning("module");
endmodule

module t;
  t_warn_suppression sub ();
endmodule
