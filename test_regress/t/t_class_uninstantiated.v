// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Member;
  int x = 1;
endclass

class Base;
  int b = 2;
  int q[$];
  virtual function int get();
    return b;
  endfunction
endclass

class NeverVirt extends Base;
  Member m;
  function new();
    m = new;
  endfunction
  virtual function int get();
    return 3;
  endfunction
endclass

class NeverPlain;
  Member m;
  int q[$];
endclass

class Created extends Base;
  Member m;
  function new();
    super.new();
    m = new;
  endfunction
  virtual function int get();
    return 4;
  endfunction
endclass

module t;
  initial begin
    Base bh;
    Created c;
    Created c2;
    NeverVirt nv;
    NeverPlain np;
    c  = new;
    bh = c;
    `checkd($cast(nv, bh), 0);
    `checkd($cast(c2, bh), 1);
    `checkd(bh.get(), 4);
    c2 = new c;
    `checkd(c2.get(), 4);
    `checkd(c2.m.x, 1);
    `checkd(np == null, 1);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
