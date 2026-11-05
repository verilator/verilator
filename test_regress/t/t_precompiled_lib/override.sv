// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package libpkg;
  virtual class base;
    pure virtual function string name();
    function string show();
      return {"show: ", name()};
    endfunction
  endclass
endpackage
