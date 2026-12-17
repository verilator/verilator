// DESCRIPTION: Verilator: Test randomization with unsupported solve..before
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Inner;
  rand bit [6:0] m_x;
  constraint c_range {m_x inside {[0 : 1]};}
endclass

class Middle;
  rand Inner m_obj;
endclass

class Outer;
  rand Middle m_mid_arr[2];
  int m_index = 0;

  function new();
    foreach (m_mid_arr[index]) begin
      m_mid_arr[index] = new;
      m_mid_arr[index].m_obj = new;
    end
  endfunction

  constraint c_order {
    // verilator lint_off CONSTRAINTIGN
    solve m_mid_arr[((m_index*2)/2)].m_obj.m_x before m_mid_arr[((m_index*2)/2)+1].m_obj.m_x;
    // verilator lint_on CONSTRAINTIGN
    m_mid_arr[0].m_obj.m_x != m_mid_arr[1].m_obj.m_x;
  }
endclass

module t;
  initial begin
    automatic Outer obj = new;
    repeat (32) begin
      automatic int res = obj.randomize();
      `checkd(res, 1);
      `checkd(obj.m_mid_arr[0].m_obj.m_x != obj.m_mid_arr[1].m_obj.m_x, 1);
    end
    $display("*-* All Finished *-*");
    $finish;
  end
endmodule
