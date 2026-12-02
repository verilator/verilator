// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='%0d' exp='%0d'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Base;
  function new();
    set_cfg();
  endfunction
  virtual function void set_cfg();
  endfunction
endclass

class Derived extends Base;
  bit flag;
  int init = 5;  // IEEE 1800-2023 8.7: set after super.new
  function new();
    super.new();
  endfunction
  virtual function void set_cfg();
    flag = 1'b1;
    init = 7;
  endfunction
endclass

class DerivedImplicit extends Base;
  bit flag;
  virtual function void set_cfg();
    flag = 1'b1;
  endfunction
endclass

module t;
  initial begin
    automatic Derived d = new;
    automatic DerivedImplicit di = new;
    `checkd(d.flag, 1'b1);
    `checkd(d.init, 5);
    `checkd(di.flag, 1'b1);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
