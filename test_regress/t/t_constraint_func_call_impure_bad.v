// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Christopher Onyiuke
// SPDX-License-Identifier: CC0-1.0

class Cls;
  rand bit [7:0] x;
  rand bit [7:0] y;

  function bit [7:0] side_effect(bit [7:0] a);
    $write("side effect\n");
    return a;
  endfunction

  function bit [7:0] wrap_expr(bit [7:0] a);
    bit [7:0] tmp;
    tmp = side_effect(a);
    return tmp;
  endfunction

  function bit [7:0] wrap_arg(bit [7:0] a);
    return a + 1;
  endfunction

  // IEEE 1800-2023 18.5.11: functions in constraints shall have no side effects
  constraint c_expr {x <= wrap_expr(y);}
  constraint c_arg {x <= wrap_arg(side_effect(y));}
endclass

module t;
  Cls obj;

  initial begin
    obj = new;
    void'(obj.randomize());
  end
endmodule
