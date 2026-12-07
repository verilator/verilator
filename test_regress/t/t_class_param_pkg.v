// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2020 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkp(gotv,expv_s) do begin string gotv_s; gotv_s = $sformatf("%p", gotv); if ((gotv_s) != (expv_s)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv_s), (expv_s)); `stop; end end while(0);
// verilog_format: on

// See also t_class_param_mod.v

package Pkg;
  typedef class Cls;

  class Wrap #(
      parameter P = 13
  );
    function int get_p;
      return c1.get_p();
    endfunction
    function new;
      c1 = new;
    endfunction
    Cls #(PMINUS1 + 1) c1;
    localparam PMINUS1 = P - 1;  // Checking works when last
  endclass

  class Wrap2 #(
      parameter P = 35
  );
    function int get_p;
      return c1.get_p();
    endfunction
    function new;
      c1 = new;
    endfunction
    Wrap #(PMINUS1 + 1) c1;
    localparam PMINUS1 = P - 1;  // Checking works when last
  endclass

  class Cls #(
      parameter PBASE = 12
  );
    bit [PBASE-1:0] member;
    function bit [PBASE-1:0] get_member;
      return member;
    endfunction
    static function int get_p;
      return PBASE;
    endfunction
    typedef enum {E_PBASE = PBASE} enum_t;
    typedef logic [PBASE-1:0] wide_t;
  endclass

  typedef Pkg::Cls#(8) Cls8_t;

  mailbox #(Cls) mbox;
  mailbox #(Cls#(8)) mbox8;
endpackage

// Same class name as in Pkg, with a different body
package Pkg2;
  class Cls #(
      parameter PBASE = 12
  );
    int tag;
    typedef logic [PBASE+9:0] wide_t;
    static function int get_p;
      return PBASE + 100;
    endfunction
  endclass

  mailbox #(Cls) mbox;
  mailbox #(Cls#(8)) mbox8;
endpackage

class Owner #(
    parameter N = 1
);
  typedef Pkg::Cls#(N) pkg_t;
  pkg_t::wide_t narrow;
  Pkg2::Cls#(N)::wide_t wide;
  function int wide_bits;
    return $bits(wide);
  endfunction
  function int narrow_bits;
    return $bits(narrow);
  endfunction
endclass

module t;

  Pkg::Cls c12;
  Pkg::Cls #(.PBASE(4)) c4;
  Pkg::Cls8_t c8;
  Pkg::Wrap #(.P(16)) w16;
  Pkg::Wrap2 #(.P(32)) w32;
  initial begin
    c12 = new;
    c4 = new;
    c8 = new;
    w16 = new;
    w32 = new;
    if (Pkg::Cls#()::PBASE != 12) $stop;
    if (Pkg::Cls#(4)::PBASE != 4) $stop;
    if (Pkg::Cls8_t::PBASE != 8) $stop;

    if (Pkg::Cls#()::E_PBASE != 12) $stop;
    if (Pkg::Cls#(4)::E_PBASE != 4) $stop;
    if (Pkg::Cls8_t::E_PBASE != 8) $stop;

    if (c12.PBASE != 12) $stop;
    if (c4.PBASE != 4) $stop;
    if (c8.PBASE != 8) $stop;

    if (Pkg::Cls#()::get_p() != 12) $stop;
    if (Pkg::Cls#(4)::get_p() != 4) $stop;
    if (Pkg::Cls8_t::get_p() != 8) $stop;

    if (c12.get_p() != 12) $stop;
    if (c4.get_p() != 4) $stop;
    if (c8.get_p() != 8) $stop;
    if (w16.get_p() != 16) $stop;
    if (w32.get_p() != 32) $stop;

    // verilator lint_off WIDTH
    c12.member = 32'haaaaaaaa;
    c4.member = 32'haaaaaaaa;
    c8.member = 32'haaaaaaaa;
    // verilator lint_on WIDTH
    if (c12.member != 12'haaa) $stop;
    if (c4.member != 4'ha) $stop;
    if (c12.get_member() != 12'haaa) $stop;
    if (c4.get_member() != 4'ha) $stop;
    `checkp(c12, "'{member:'haaa}");
    `checkp(c4, "'{member:'ha}");

    // Same-named classes in different packages are different classes
    begin
      Pkg2::Cls #(8) p2c8;
      Pkg::Cls got;
      Pkg2::Cls got2;
      p2c8 = new;
      `checkd(Pkg2::Cls#(8)::get_p(), 108);
      `checkd(p2c8.get_p(), 108);
      `checkd(c8.get_p(), 8);

      Pkg::mbox = new;
      Pkg2::mbox = new;
      c12.member = 12'h123;
      Pkg::mbox.put(c12);
      got2 = new;
      got2.tag = 5;
      Pkg2::mbox.put(got2);
      Pkg::mbox.get(got);
      `checkd(got.member, 12'h123);
      got2 = null;
      Pkg2::mbox.get(got2);
      `checkd(got2.tag, 5);

      Pkg::mbox8 = new;
      Pkg2::mbox8 = new;
      Pkg::mbox8.put(c8);
      Pkg2::mbox8.put(p2c8);
      Pkg::mbox8.get(c8);
      Pkg2::mbox8.get(p2c8);
      `checkd(c8.get_p(), 8);
      `checkd(p2c8.get_p(), 108);
    end

    // Typedefs of same-named classes in different packages
    begin
      Owner #(3) owner3;
      owner3 = new;
      `checkd(owner3.wide_bits(), 13);
      `checkd(owner3.narrow_bits(), 3);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
