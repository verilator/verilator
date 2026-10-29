// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2022 Antmicro Ltd
// SPDX-License-Identifier: CC0-1.0

class Cls;
endclass : Cls

class Cls2;
endclass

class ClsExt extends Cls;
endclass

typedef Cls2 cls2_t;

module sub;
  class ClsStatic;
    static int s_value;
  endclass
  ClsStatic c;
endmodule

module t;
  Cls c;
  Cls2 c2;
  cls2_t ct2;
  ClsExt c_ext;
  sub i_sub0 ();
  sub i_sub1 ();

  task t(Cls c);
  endtask
  function void f(ClsExt c);
  endfunction

  initial begin
    c = 0;
    c = 1;
    c = c2;
    c_ext = c;
    ct2 = c;
    i_sub0.c = i_sub1.c;  // Each instance declares its own type

    t(0);
    t(1);
    t(c2);
    f(c);
  end
endmodule
