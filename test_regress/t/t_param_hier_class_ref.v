// DESCRIPTION: Verilator: Hierarchical references into members of specialized modules,
// interfaces and classes resolve in each instance's own specialization
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eric Mejdrich
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module sub #(
    parameter int W = 3
);
  class C;
    static function int f();
      return W;
    endfunction
    class D;
      static function int g();
        return W + 1;
      endfunction
    endclass
  endclass
  class Obj;
    function int f();
      return W * 2;
    endfunction
  endclass
  typedef enum int {
    A = W,
    B
  } e_t;
  Obj obj = new;
  function int fn();
    return W * 3;
  endfunction
endmodule

interface ifc #(
    parameter int W = 3
);
  int x;
  class C;
    static function int f();
      return W;
    endfunction
  endclass
  covergroup cg;
    coverpoint x {bins b[W] = {[0 : W - 1]};}
  endgroup
  cg cov = new;
endinterface

module user (
    ifc i,
    output int r
);
  initial r = i.C::f();
endmodule

class P #(
    type T = int,
    int N = 3
);
  class Inner;
    static function int g();
      return $bits(T);
    endfunction
  endclass
  typedef enum int {X = N} e_t;
  static function int h();
    e_t e = X;
    return int'(e);
  endfunction
endclass

module t;
  sub s1 ();
  sub #(7) s2 ();
  ifc i1 ();
  ifc #(7) i2 ();
  int r1, r2;
  user u1 (i1, r1);
  user u2 (i2, r2);

  initial begin
    #1;
    // Class in a module
    `checkd(s1.C::f(), 3);
    `checkd(s2.C::f(), 7);
    `checkd(s1.C::D::g(), 4);
    `checkd(s2.C::D::g(), 8);
    `checkd(s1.obj.f(), 6);
    `checkd(s2.obj.f(), 14);
    // Enum and function in a module
    `checkd(s1.A, 3);
    `checkd(s2.A, 7);
    `checkd(s1.fn(), 9);
    `checkd(s2.fn(), 21);
    // Class in an interface, by cell and through a port
    `checkd(i1.C::f(), 3);
    `checkd(i2.C::f(), 7);
    `checkd(i1.C.f(), 3);
    `checkd(i2.C.f(), 7);
    `checkd(r1, 3);
    `checkd(r2, 7);
    // Covergroup in an interface
    i1.x = 1;
    i2.x = 5;
    i1.cov.sample();
    i2.cov.sample();
    // Members nested in a class template
    `checkd(P#()::Inner::g(), 32);
    `checkd(P#(byte)::Inner::g(), 8);
    `checkd(P#()::h(), 3);
    `checkd(P#(int, 9)::h(), 9);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
