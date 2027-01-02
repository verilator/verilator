// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2020 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

class Base1;
  int memb1;
endclass

class Cls2 extends Base1;
  int memb2;
endclass

module t;
  initial begin
    Cls2 c;
    c.memb3 = 3;  // Not found
    c.missing.f = 1;
    c.missing.a.f = 1;
    c.missing.delete();
  end
endmodule
