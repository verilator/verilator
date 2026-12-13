// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

class Cls;
  rand bit [7:0] x;
  rand bit [7:0] y;

  function bit [7:0] control_func(bit [7:0] m);
    bit [7:0] tmp;
    if (m > 0) tmp = m + 1;
    else tmp = m + 2;
    return tmp;
  endfunction

  function bit [7:0] static_func(bit [7:0] m);
    static bit [7:0] tmp = 1;
    return tmp + m;
  endfunction

  function bit [7:0] static_reset_func(bit [7:0] m);
    static bit [7:0] tmp;
    return tmp + m;
  endfunction

  function bit [7:0] no_ret_func(bit [7:0] m);
    bit [7:0] tmp;
    tmp = m + 1;
  endfunction

  function bit [7:0] partial_then_control(bit [7:0] m);
    bit [7:0] tmp;
    partial_then_control = m + 1;
    tmp = m;
    if (m > 0) tmp = m + 2;
    return tmp;
  endfunction

  function bit [7:0] reads_ret_func(bit [7:0] m);
    bit [7:0] tmp;
    tmp = reads_ret_func;
    reads_ret_func = m;
    return tmp;
  endfunction

  function bit [7:0] skip_jump_func(bit [7:0] m);
    skip_jump_func = m + 8'h10;
    begin : jump_blk
      if (m > 8'h05) disable jump_blk;
      skip_jump_func = m;
    end
    return skip_jump_func;
  endfunction

  constraint c {x <= control_func(y);}
  constraint d {x <= static_func(y);}
  constraint e {x <= static_reset_func(y);}
  constraint f {x <= no_ret_func(y);}
  constraint g {x <= partial_then_control(y);}
  constraint h {x <= reads_ret_func(y);}
  constraint i {x <= skip_jump_func(y);}
endclass

module t;
  Cls obj;

  initial begin
    obj = new;
    void'(obj.randomize());
  end
endmodule
