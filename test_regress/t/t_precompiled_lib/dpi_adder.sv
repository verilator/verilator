// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

package dpi_adder_pkg;
  import "DPI-C" function int dpi_add(int a, int b);

  class adder;
    function int add(int a, int b);
      return dpi_add(a, b);
    endfunction
  endclass
endpackage
