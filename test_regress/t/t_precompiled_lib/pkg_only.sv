// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

package pkg_only;
  int counter = 3;
  function automatic void bump(int by);
    counter += by;
  endfunction
endpackage
