// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

module child;
  localparam int W = get_value();
endmodule

module t;
  function automatic int get_value();
    return 1;
  endfunction
  child c ();
endmodule
