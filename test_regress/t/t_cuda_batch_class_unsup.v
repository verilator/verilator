// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eduardo Schwarz Danni
// SPDX-License-Identifier: CC0-1.0

module t;
  import "DPI-C" function int host_fn(input int a);
  export "DPI-C" function exp_fn;
  function int exp_fn(input int a);
    return a + 1;
  endfunction

  class Base;
    virtual function int get();
      return 1;
    endfunction
  endclass

  class C extends Base;
    int v;
    function new();
      v = 2;
    endfunction
    virtual function int get();
      return v;
    endfunction
    function int plain();
      return v + 1;
    endfunction
    function int rnd();
      return $urandom;
    endfunction
  endclass

  logic clk = 0;
  always #5 clk = ~clk;
  int cyc = 0;
  int r = 0;
  C c;
  initial c = new;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    c = new;
    r = host_fn(cyc);
    r = exp_fn(r);
    r = c.get();
    r = c.plain();
    r = r + c.rnd();
    if (cyc == 5) $finish;
  end
endmodule
