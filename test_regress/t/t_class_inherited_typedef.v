// DESCRIPTION: Inherited typedefs as qualifiers for static members and types
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

class Wrapper #(type T = byte);
  typedef T value_t;

  static function int width();
    return $bits(T);
  endfunction
endclass

class Base #(type T = byte);
  typedef Wrapper#(T) public_t;
  protected typedef Wrapper#(T) protected_t;
  local typedef Wrapper#(T) private_t;

  static function int privateWidth();
    return Base#(T)::private_t::width();
  endfunction
endclass

typedef class Leaf;

class User;
  Leaf::public_t::value_t value;

  static function int f();
    return Leaf::public_t::width();
  endfunction
endclass

virtual class Mid extends Base#(shortint);
endclass

class Leaf extends Mid;
  static function bit protectedWidthsMatch();
    return Leaf::protected_t::width() == 16 && Base#(shortint)::protected_t::width() == 16;
  endfunction
endclass

typedef Wrapper#(byte) public_t;
typedef Wrapper#(byte) global_t;

class Wide extends Base#(longint);
  public_t::value_t value;
  protected_t::value_t protected_value;
endclass

class Wide2 extends Base#(longint);
  class Inner;
    public_t::value_t value;
    protected_t::value_t protected_value;
    global_t::value_t global_value;
  endclass
  class InnerShadow;
    typedef Wrapper#(shortint) public_t;
    public_t::value_t value;
  endclass
endclass

class Shadow extends Mid;
  typedef Wrapper#(int) public_t;
endclass

interface class IPlain;
  typedef shortint value_t;
endclass

interface class ILeft extends IPlain;
endclass

interface class IRight extends IPlain;
endclass

interface class IDiamond extends ILeft, IRight;
endclass

class Impl implements IDiamond;
  protected typedef IDiamond protected_t;
  local typedef IDiamond private_t;
  Impl::private_t::value_t private_value;
endclass

class DerivedImpl extends Impl;
  Impl::protected_t::value_t protected_value;
endclass

interface class IBase #(type T = byte);
  typedef Wrapper#(T) public_t;
endclass

// Parameterized base listed after another base
interface class ISecond extends IPlain, IBase#(int);
endclass

// Parameterized base reached through a non-parameterized later base
interface class IMid extends IBase#(shortint);
endclass

interface class IDeep extends IPlain, IMid;
endclass

module t;
  Leaf::public_t::value_t leaf_value;
  Wide::public_t::value_t wide_value;
  ISecond::public_t::value_t second_value;
  IDeep::public_t::value_t deep_value;

  initial begin
    User u;
    Wide wide;
    Wide2::Inner inner;
    Wide2::InnerShadow shadow;
    DerivedImpl impl;
    impl = new;
    `checkd($bits(impl.private_value), 16);
    `checkd($bits(impl.protected_value), 16);
    u = new;
    wide = new;
    `checkd($bits(wide.value), 64);
    `checkd($bits(wide.protected_value), 64);
    inner = new;
    `checkd($bits(inner.value), 64);
    `checkd($bits(inner.protected_value), 64);
    `checkd($bits(inner.global_value), 8);
    shadow = new;
    `checkd($bits(shadow.value), 16);
    `checkd($bits(u.value), 16);
    `checkd(User::f(), 16);
    `checkd($bits(leaf_value), 16);
    `checkd($bits(wide_value), 64);
    `checkd(Base#(byte)::public_t::width(), 8);
    `checkd(Mid::public_t::width(), 16);
    `checkd(Leaf::public_t::width(), 16);
    `checkd(Wide::public_t::width(), 64);
    `checkd(Shadow::public_t::width(), 32);
    `checkd(Leaf::protectedWidthsMatch(), 1);
    `checkd(Leaf::privateWidth(), 16);
    `checkd($bits(second_value), 32);
    `checkd($bits(deep_value), 16);
    `checkd(ISecond::public_t::width(), 32);
    `checkd(IDeep::public_t::width(), 16);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
