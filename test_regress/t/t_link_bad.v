// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

interface ifc;
  logic a;
  int v;
  function void fn();
  endfunction
  modport m(input a, import fn, output v);
  modport m2(import a);
  modport m3(input fn);
  initial begin
    int x;
    x = m;
  end
endinterface

module t;
  int i;
  ifc ifc_i ();

  function void Nope::f();
  endfunction
  function void i::g();
  endfunction
endmodule
