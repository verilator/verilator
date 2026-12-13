// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

class Fwd;
  int x = 1;
endclass

class Imp;
  int y = 2;
endclass

class BaseMem;
  int z = 3;
endclass

class Param;
  int p = 4;
endclass

class Ret;
  int r = 5;
endclass

class Pool;
endclass

class Base;
  BaseMem m_bm;
endclass

class Derived extends Base;
  Fwd m_fwd;
  function int get();
    Imp i = new;
    return i.y;
  endfunction
  function int take(Param p);
    return p == null ? 6 : p.p;
  endfunction
  function Ret make();
    Ret r = new;
    return r;
  endfunction
endclass

class User;
  function int run(Derived d);
    return d.take(null) + d.make().r;
  endfunction
endclass

module t;
  Derived d;
  User u;
  Pool pools[$];
  initial begin
    pools = '{null, null, null};
    if (pools.size() != 3) $stop;
    d = new;
    u = new;
    if (d.get() != 2) $stop;
    if (u.run(d) != 11) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
