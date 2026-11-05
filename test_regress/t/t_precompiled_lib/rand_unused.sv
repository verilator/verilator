// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Nothing here calls randomize()
package nrp;
  class packet;
    rand bit [7:0] data;
  endclass
endpackage
