// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// The upward search for 'shadow_value()' finds the instance of 'shadow_mid' first
module shadow_leaf;
  function automatic int value();
    return shadow_value();
  endfunction
endmodule

module shadow_mid;
  shadow_leaf shadow_value();
endmodule

// 'func()' call in 'A' must not find 'func' definition
module A;
   initial func();
endmodule

module B;
   function int func();
   endfunction
   A a();
endmodule

module C;
   A a();
endmodule

// 'super.' and 'this.' name only class members, so must not find 't.missing'
module t;
  function automatic int missing();
    return 1;
  endfunction

  function automatic int shadow_value();
    return 3;
  endfunction
  shadow_mid m();

  B b();
  C c();

  class Base;
  endclass

  class Derived extends Base;
    function int from_super();
      return super.missing();
    endfunction

    function int from_this();
      return this.missing();
    endfunction
  endclass
endmodule
