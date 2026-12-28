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

  class Counter #(
      type T = int
  );
    static int count;
    static function int next();
      ++count;
      return count;
    endfunction
  endclass
  class Named;
    typedef enum {
      ZERO,
      ONE
    } enum_t;
  endclass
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
  class Named;
    typedef enum {
      ZERO,
      ONE
    } enum_t;
  endclass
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

// Same type names in instances of a module, for which 'blk' is not the same
module sub;
  class Cls;
    int m;
  endclass
  typedef struct {
    int m;
    string s;
  } struct_t;
  typedef enum {
    ZERO,
    ONE,
    TWO
  } enum_t;
  typedef enum bit {
    LOW,
    HIGH
  } bit_enum_t;
  typedef struct packed {bit m;} bit_struct_t;
  mailbox #(Cls) cls_box = new;
  mailbox #(struct_t) struct_box = new;
  mailbox #(enum_t) enum_box = new;
  // A type taken from a conditional is still the type of this instance
  logic sel = 1'b1;
  bit_enum_t enum_val;
  bit_struct_t struct_val;
  function automatic int enum_count();
    return Pkg::Counter#(type (sel ? enum_val : enum_val))::next();
  endfunction
  function automatic int struct_count();
    return Pkg::Counter#(type (sel ? struct_val : struct_val))::next();
  endfunction
  class ParamCls #(
      parameter N = 1
  );
  endclass
  typedef ParamCls#(8) queue_t[$];
  function automatic int queue_count();
    return Pkg::Counter#(queue_t)::next();
  endfunction
  function automatic int through_boxes();
    Cls c = new;
    struct_t s;
    enum_t e;
    c.m = blk.val;
    void'(cls_box.try_put(c));
    void'(cls_box.try_get(c));
    s.m = c.m + 1;
    void'(struct_box.try_put(s));
    void'(struct_box.try_get(s));
    void'(enum_box.try_put(s.m == 1 ? ONE : TWO));
    void'(enum_box.try_get(e));
    return int'(e);
  endfunction
endmodule

// Same type names in an interface with different parameters
interface param_ifc #(
    parameter W = 1
);
  typedef enum {
    ZERO,
    ONE
  } enum_t;
  typedef struct {
    int m;
    string s;
  } struct_t;
  mailbox #(enum_t) enum_box = new;
  mailbox #(struct_t) struct_box = new;
  function automatic int through_boxes();
    enum_t e;
    struct_t s;
    void'(enum_box.try_put(ONE));
    void'(enum_box.try_get(e));
    s.m = int'(e) + W;
    void'(struct_box.try_put(s));
    s.m = 0;
    void'(struct_box.try_get(s));
    return s.m;
  endfunction
endinterface

// A type of a module with different parameters, as the parameter of a module
module enum_port #(
    parameter type T = int
) (
    input T value
);
  int value_int;
  assign value_int = int'(value);
endmodule
module enum_user #(
    parameter W = 1
);
  typedef enum logic [3:0] {
    IDLE = 5,
    BUSY = 6
  } enum_t;
  enum_t value = BUSY;
  enum_port #(.T(enum_t)) i_port (.value);
endmodule

module module_type #(
    parameter W = 1
);
  typedef struct packed {bit [2:0] m;} [1:0] struct_array_t;
  localparam int BITS = $bits(struct_array_t) * W;
  function automatic int count();
    return Pkg::Counter#(struct_array_t)::next();
  endfunction
endmodule

module t;

  // A type used for a parameter of the module declaring it, which has different values
  module_type #(.W(4)) i_module_type4 ();
  module_type #(.W(6)) i_module_type6 ();
  initial begin
    `checkd(i_module_type4.count(), 1);
    `checkd(i_module_type4.count(), 2);
    `checkd(i_module_type6.count(), 1);
  end

  // Types of a module with different parameter values
  enum_user i_enum_user ();
  enum_user #(.W(24)) i_enum_user24 ();
  final begin
    `checkd(i_enum_user.i_port.value_int, 6);
    `checkd(i_enum_user24.i_port.value_int, 6);
  end

  // Types of an interface with different parameter values
  param_ifc #(.W(4)) i_param_ifc4 ();
  param_ifc #(.W(7)) i_param_ifc7 ();
  initial begin
    `checkd(i_param_ifc4.through_boxes(), 5);
    `checkd(i_param_ifc7.through_boxes(), 8);
  end

  // Types of same-named classes in different packages
  initial begin
    `checkd(Pkg::Counter#(Pkg::Named::enum_t)::next(), 1);
    `checkd(Pkg::Counter#(Pkg::Named::enum_t)::next(), 2);
    `checkd(Pkg::Counter#(Pkg2::Named::enum_t)::next(), 1);
  end

  // Types of each specialization of a class
  class Types #(
      parameter N = 1
  );
    typedef enum {
      ZERO,
      ONE
    } enum_t;
    typedef struct packed {bit m;} struct_t;
    static function int enum_count();
      return Pkg::Counter#(enum_t)::next();
    endfunction
    static function int struct_count();
      return Pkg::Counter#(struct_t)::next();
    endfunction
  endclass
  initial begin
    `checkd(Types#(1)::enum_count(), 1);
    `checkd(Types#(1)::enum_count(), 2);
    `checkd(Types#(2)::enum_count(), 1);
    `checkd(Types#(1)::struct_count(), 1);
    `checkd(Types#(2)::struct_count(), 1);
  end

  // Types of each function and block
  function automatic int func1_count();
    typedef enum {
      ZERO,
      ONE
    } enum_t;
    return Pkg::Counter#(enum_t)::next();
  endfunction
  function automatic int func2_count();
    typedef enum {
      ZERO,
      ONE
    } enum_t;
    return Pkg::Counter#(enum_t)::next();
  endfunction
  initial begin
    `checkd(func1_count(), 1);
    `checkd(func1_count(), 2);
    `checkd(func2_count(), 1);
    begin : blk1
      typedef struct packed {bit m;} struct_t;
      `checkd(Pkg::Counter#(struct_t)::next(), 1);
    end
    begin : blk2
      typedef struct packed {bit m;} struct_t;
      `checkd(Pkg::Counter#(struct_t)::next(), 1);
    end
  end

  // Types of each generate block, also an anonymous type
  for (genvar i = 0; i < 2; ++i) begin : gen_types
    typedef enum {
      ZERO,
      ONE
    } enum_t;
    typedef struct packed {bit [2:0] m;} struct_t;
    typedef struct {
      int m;
      string s;
    } unpacked_t;
    mailbox #(unpacked_t) box = new;
    function automatic int through_box();
      unpacked_t u;
      u.m = i + 5;
      void'(box.try_put(u));
      u.m = 0;
      void'(box.try_get(u));
      return u.m;
    endfunction
    function automatic int enum_count();
      return Pkg::Counter#(enum_t)::next();
    endfunction
    function automatic int struct_count();
      return Pkg::Counter#(struct_t)::next();
    endfunction
    struct packed {bit [2:0] m;} anon;
    function automatic int anon_count();
      return Pkg::Counter#(type (anon))::next();
    endfunction
    enum {
      LOW,
      HIGH
    } anon_enum;
    localparam ANON_ENUM_BITS = $bits(anon_enum);  // Uses the type before the class does
    function automatic int anon_enum_count();
      return Pkg::Counter#(type (anon_enum))::next() * ANON_ENUM_BITS;
    endfunction
    struct {int m;} anon_unpacked;
    localparam ANON_UNPACKED_BITS = $bits(anon_unpacked);  // Same
    function automatic int anon_unpacked_count();
      return Pkg::Counter#(type (anon_unpacked))::next() * ANON_UNPACKED_BITS;
    endfunction
    // Types without a name of their own
    typedef struct {int m;} struct_queue_t[$];
    function automatic int struct_queue_count();
      return Pkg::Counter#(struct_queue_t)::next();
    endfunction
    typedef enum {
      OFF,
      ON
    } enum_array_t[2];
    function automatic int enum_array_count();
      return Pkg::Counter#(enum_array_t)::next();
    endfunction
    typedef union packed {
      bit [2:0] m;
      bit [2:0] n;
    } union_assoc_t[string];
    function automatic int union_assoc_count();
      return Pkg::Counter#(union_assoc_t)::next();
    endfunction
    localparam type local_t = struct packed {bit [2:0] m;};
    function automatic int local_count();
      return Pkg::Counter#(local_t)::next();
    endfunction
  end
  initial begin
    `checkd(gen_types[0].through_box(), 5);
    `checkd(gen_types[1].through_box(), 6);
    `checkd(gen_types[0].enum_count(), 1);
    `checkd(gen_types[0].enum_count(), 2);
    `checkd(gen_types[1].enum_count(), 1);
    `checkd(gen_types[0].struct_count(), 1);
    `checkd(gen_types[1].struct_count(), 1);
    `checkd(gen_types[0].anon_count(), 1);
    `checkd(gen_types[1].anon_count(), 1);
    `checkd(gen_types[0].anon_enum_count(), 32);
    `checkd(gen_types[1].anon_enum_count(), 32);
    `checkd(gen_types[0].anon_unpacked_count(), 32);
    `checkd(gen_types[1].anon_unpacked_count(), 32);
    `checkd(gen_types[0].struct_queue_count(), 1);
    `checkd(gen_types[1].struct_queue_count(), 1);
    `checkd(gen_types[0].enum_array_count(), 1);
    `checkd(gen_types[1].enum_array_count(), 1);
    `checkd(gen_types[0].union_assoc_count(), 1);
    `checkd(gen_types[1].union_assoc_count(), 1);
    `checkd(gen_types[0].local_count(), 1);
    `checkd(gen_types[1].local_count(), 1);
  end

  // Types of instances of a module which refers upward
  if (1) begin : gen0
    if (1) begin : blk
      int val = 0;
    end
    sub i_sub ();
  end
  if (1) begin : gen1
    if (1) begin : blk
      int val = 1;
    end
    sub i_sub ();
  end
  initial begin
    `checkd(gen0.i_sub.through_boxes(), 1);
    `checkd(gen0.i_sub.enum_count(), 1);
    `checkd(gen0.i_sub.struct_count(), 1);
    `checkd(gen0.i_sub.queue_count(), 1);
    `checkd(gen1.i_sub.through_boxes(), 2);
    `checkd(gen1.i_sub.enum_count(), 1);
    `checkd(gen1.i_sub.struct_count(), 1);
    `checkd(gen1.i_sub.queue_count(), 1);
  end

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
