// DESCRIPTION: Inherited typedef scope qualifiers respect class visibility
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

class Wrapper #(type T = byte);
  typedef T value_t;

  static function int width();
    return $bits(T);
  endfunction
endclass

class Base #(type T = byte);
  local typedef Wrapper#(T) private_t;
  protected typedef Wrapper#(T) protected_t;
endclass

class Derived extends Base#(shortint);
  static function int privateWidth();
    return Derived::private_t::width();
  endfunction
endclass

module t;
  Derived::protected_t::value_t inaccessible;

  initial begin
    $display("%0d", Derived::private_t::width());
    $display("%0d", Derived::protected_t::width());
    $display("%0d", Derived::absent_t::width());
  end
endmodule

class Inner;
  typedef int value_t;
endclass

class PlainBase;
  local typedef Inner private_t;
endclass

class PlainDerived extends PlainBase;
  private_t::value_t inaccessible;
endclass
