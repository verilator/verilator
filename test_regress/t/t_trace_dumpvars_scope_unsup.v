// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Vladimir Silyaev
// SPDX-License-Identifier: CC0-1.0

class Cls;
  static task dump();
    $dumpvars(1, t);  // In a class
  endtask
endclass

module t;
  initial Cls::dump();
endmodule
