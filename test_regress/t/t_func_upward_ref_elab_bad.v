// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// 'func()' call in 'inst_leaf' must not find 'func' definition when instanced under 'inst_c'
module inst_leaf;
  initial func();
endmodule

module inst_b;
  function int func();
  endfunction
  inst_leaf a ();
endmodule

module inst_c;
  inst_leaf a ();
endmodule

// Parameter values cannot call functions found by upward search
module param_child;
  localparam int W = get_value();
endmodule

module t;
  function automatic int get_value();
    return 1;
  endfunction

  inst_b b ();
  inst_c c ();
  param_child p ();
endmodule
