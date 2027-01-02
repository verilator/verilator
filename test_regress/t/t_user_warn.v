// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

function automatic integer test_func();
  $info("function info 1");
  $info("function info 2");
  $warning("function warning 1");
  $warning("function warning 2");
  return 0;
endfunction

module t_warn_suppression #(
    parameter unsigned A = test_func()
);
  $info("module info 1");
  $info("module info 2");
  $warning("module warning 1");
  $warning("module warning 2");
  $error("module error 1");
  $error("module error 2");
  $fatal(0, "module fatal 1");
  $fatal(0, "module fatal 2");
endmodule

module t;
  t_warn_suppression sub ();
endmodule

// this text tests a content match
