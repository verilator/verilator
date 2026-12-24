// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

module child;
  localparam int W = $bits(get_value());
endmodule

module t;
  function automatic logic [6:0] get_value();
    return '0;
  endfunction
  child c ();
endmodule
