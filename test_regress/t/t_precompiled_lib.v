// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class UserDerived extends Packet;
  extern function new(bit [7:0] addr = 0, bit [31:0] data = 0);
  extern function string user_derived_print();
  extern function string print();
endclass

class UserDerivedDerived extends UserDerived;
  extern function new(bit [7:0] addr = 0, bit [31:0] data = 0);
  extern function string print();
endclass

function UserDerived::new(bit [7:0] addr = 0, bit [31:0] data = 0);
  this.addr = addr;
  this.data = data;
endfunction

function string UserDerived::user_derived_print();
  return {"user derived: ", print()};
endfunction

function string UserDerived::print();
  return {"ud ", super.print()};
endfunction

function UserDerivedDerived::new(bit [7:0] addr = 0, bit [31:0] data = 0);
  this.addr = addr;
  this.data = data;
endfunction

function string UserDerivedDerived::print();
  return {"udd ", super.print()};
endfunction

class print_user;
  pkg_base::base_packed_t m_s;
  pkg_base::base_unpacked_t m_u;
endclass

module t;
  import libpkg::*;
  import lib_pkg::*;

  class mid extends base;
    static int unsigned calls = 0;
    string m_tag;

    function new();
      m_tag = "mid";
    endfunction

    virtual function string name();
      calls++;
      return decorate(m_tag);
    endfunction

    function string decorate(string s);
      return {"[", s, "]"};
    endfunction
  endclass

  class leaf extends mid;
    function new();
      super.new();
      m_tag = "leaf";
    endfunction
    virtual function string name();
      return {"leaf<", super.name(), ">"};
    endfunction
  endclass

  class test extends lib_test;
    typedef component_registry #(test, "test") type_id;
    static function type_id get_type();
      return type_id::get();
    endfunction
    virtual function object_wrapper get_object_type();
      return type_id::get();
    endfunction
    static function string type_name();
      return "test";
    endfunction
    virtual function string get_type_name();
      return "test";
    endfunction

    function new(string name);
      super.new(name);
    endfunction

    virtual function string report_phase();
      return {super.report_phase(), " passed"};
    endfunction
  endclass

  task automatic check_packet();
    automatic Packet p = new(8'hFF, 32'hDEADBEEF);
    automatic time start = $time;
    `checks(p.print(), "addr=ff data=deadbeef");
    fork
      p.send();
      p.wait_done();
    join
    `checkd(p.received_at, start + 10);
  endtask

  task automatic check_inheritance();
    automatic Derived d = new(8'hF2, 32'hDEADBEEF);
    automatic DerivedDerived dd = new(8'hF3, 32'hDEADBEEF);
    automatic UserDerived ud = new(8'hF4, 32'hDEADBEEF);
    automatic UserDerivedDerived udd = new(8'hF5, 32'hDEADBEEF);
    `checks(d.print(), "addr=f2 data=deadbeef");
    `checks(dd.print(), "addr=f3 data=deadbeef");
    `checks(d.derived_print(), "derived: addr=f2 data=deadbeef");
    `checks(dd.derived_print(), "derived_derived: addr=f3 data=deadbeef");
    `checks(dd.derived_derived_print(), "overloaded derived: addr=f3 data=deadbeef");
    `checks(ud.print(), "ud addr=f4 data=deadbeef");
    `checks(ud.user_derived_print(), "user derived: ud addr=f4 data=deadbeef");
    `checks(udd.print(), "udd ud addr=f5 data=deadbeef");
  endtask

  // Library storage that only library code writes
  int count_view  /*verilator public_flat_rd*/;
  assign count_view = cls::count + 100;

  task automatic check_static();
    `checkd(cls::is_toggled(), 1'b1);
    cls::turn_off_toggle();
    `checkd(cls::is_toggled(), 1'b0);
    cls::turn_on_toggle();
    `checkd(cls::is_toggled(), 1'b1);
    repeat (3) begin
      cls::bump();
      #1;
      `checkd(count_view, cls::count + 100);
    end
    `checkd(cls::count, 8);
  endtask

  task automatic check_parameters();
    automatic Holder h = new();
    automatic Payload pl = new(8'hA5);
    Box #(string) box_s;
    Box #(Payload) box_p;
    Box #(int) box_i;

    // Specialization the library also made
    box_p = h.get_box();
    box_p.set(pl);
    `checkd(h.get_box().get().id, 8'ha5);

    box_i = h.m_count;
    `checkd(h.total(), 0);
    box_i.set(42);
    `checkd(h.total(), 42);

    // Specialization the library never made
    box_s = new("message 1");
    `checks(box_s.get(), "message 1");
    box_s.set("message 2");
    `checks(box_s.get(), "message 2");
  endtask

  task automatic check_override();
    automatic mid m = new();
    automatic leaf l = new();
    base b;

    `checks(m.name(), "[mid]");
    `checks(m.show(), "show: [mid]");
    `checks(l.name(), "leaf<[leaf]>");
    `checks(l.show(), "show: leaf<[leaf]>");

    b = l;
    `checks(b.name(), "leaf<[leaf]>");
    `checks(b.show(), "show: leaf<[leaf]>");

    m = l;
    `checks(m.name(), "leaf<[leaf]>");

    `checkd(mid::calls, 7);
  endtask

  task automatic check_type_id();
    `checks(run_test("test"), "test [test_top] lib_test::report_phase passed");
    // Abstract, so registered but not creatable
    `checks(run_test("lib_test"), "");
    `checks(run_test("not_registered"), "");
  endtask

  // Module-scope types, which cannot be referenced with '::'
  typedef enum logic [2:0] {
    MOD_ZERO,
    MOD_ONE
  } mod_e;
  typedef struct packed {
    mod_e e;
    logic [1:0] pad;
  } mod_t;
  typedef struct packed {
    pkg_base::base_e kind;
    logic [3:0] nib;
  } mix_t;

  task automatic check_dtype_scope();
    mod_e mod_sig;
    mod_t mod_struct;
    pkg_base::base_e m_base;
    pkg_base::base_unpacked_t m_base_unpk;
    pkg_base::base_union_t m_base_union;
    pkg_a::common_e m_a_common;
    pkg_b::common_e m_b_common;
    pkg_base::base_item::item_state_e m_item_state;
    mix_t m_mix;
    pkg_base::base_item base_itemp;
    pkg_a::a_user a_userp;
    pkg_b::b_user b_userp;
    pkg_use::using_nested usingp;
    pkg_nest::nest_user nestp;
    pkg_inherit::derived_cls derivedp;
    pkg_inherit::other_cls otherp;
    pkg_param::vec_holder #(16) vecp;
    print_user printp;
    automatic string s;

    mod_sig = MOD_ONE;
    mod_struct = '{e: MOD_ZERO, pad: 2'b01};

    m_base = pkg_base::BASE_ONE;
    m_base_unpk.len = 3;
    m_base_union.raw = '0;
    m_a_common = pkg_a::COMMON_A1;
    m_b_common = pkg_b::COMMON_B1;
    m_item_state = pkg_base::base_item::ITEM_BUSY;
    m_mix = '{kind: pkg_base::BASE_ONE, nib: 4'hc};

    base_itemp = new;
    base_itemp.m_state = pkg_base::base_item::ITEM_BUSY;
    base_itemp.m_kind = pkg_base::BASE_ONE;
    base_itemp.set_hdr('{id: 8'h5a});
    base_itemp.m_by_state[pkg_base::base_item::ITEM_BUSY] = 11;

    a_userp = new;
    a_userp.m_common = pkg_a::COMMON_A0;
    a_userp.m_base = pkg_base::BASE_ZERO;
    a_userp.m_item_state = pkg_base::base_item::ITEM_IDLE;
    a_userp.m_by_base[pkg_base::BASE_ONE] = 22;

    b_userp = new;
    b_userp.m_mine = pkg_b::COMMON_B0;
    b_userp.m_theirs = pkg_a::COMMON_A1;

    usingp = new;
    usingp.m_parent = pkg_param::seq_holder#(pkg_param::other_item)::SEQ_ROOT;
    usingp.m_vec_sel = pkg_param::vec_holder#(16)::VEC_LO;
    usingp.m_outer
      = pkg_param::outer_holder#(pkg_param::seq_holder#(pkg_param::simple_item))::OUTER_B;

    nestp = new;
    nestp.m_o = pkg_nest::outer::OUT_Y;
    nestp.m_i = pkg_nest::outer::inner::IN_Q;

    derivedp = new;
    derivedp.m_from_base = pkg_inherit::base_cls::B_TWO;

    otherp = new;
    otherp.m_b = pkg_inherit::base_cls::B_ONE;

    vecp = new;
    vecp.m_sel = pkg_param::vec_holder#(16)::VEC_HI;

    printp = new;
    printp.m_s = '{nib: 4'h3, kind: pkg_base::BASE_ONE};
    printp.m_u.len = 7;

    `checkd(mod_sig, MOD_ONE);
    `checkd(mod_struct.pad, 2'b01);
    `checkd(m_base, pkg_base::BASE_ONE);
    `checkd(m_base_unpk.len, 3);
    `checkd(m_a_common, pkg_a::COMMON_A1);
    `checkd(m_b_common, pkg_b::COMMON_B1);
    `checkd(m_item_state, pkg_base::base_item::ITEM_BUSY);
    `checkd(m_mix.nib, 4'hc);
    `checkd(m_mix.kind, pkg_base::BASE_ONE);
    `checkd(base_itemp.get_state(), pkg_base::base_item::ITEM_BUSY);
    `checkd(base_itemp.get_kind(), pkg_base::BASE_ONE);
    `checkd(base_itemp.m_hdr.id, 8'h5a);
    `checkd(a_userp.get_base(), pkg_base::BASE_ZERO);
    `checkd(a_userp.m_item_state, pkg_base::base_item::ITEM_IDLE);
    `checkd(b_userp.get_theirs(), pkg_a::COMMON_A1);
    `checkd(usingp.get_parent(), pkg_param::seq_holder#(pkg_param::other_item)::SEQ_ROOT);
    `checkd(usingp.m_vec_sel, pkg_param::vec_holder#(16)::VEC_LO);
    `checkd(nestp.m_i, pkg_nest::outer::inner::IN_Q);
    `checkd(derivedp.get_base_e(), pkg_inherit::base_cls::B_TWO);
    `checkd(otherp.m_b, pkg_inherit::base_cls::B_ONE);
    `checkd(vecp.sel(), pkg_param::vec_holder#(16)::VEC_HI);
    `checkd(printp.m_s.nib, 4'h3);
    `checkd(printp.m_u.len, 7);
    `checkd(base_itemp.m_by_state[pkg_base::base_item::ITEM_BUSY], 11);
    `checkd(a_userp.m_by_base[pkg_base::BASE_ONE], 22);
    `checkd(pkg_base::base_counter, 7);
    `checkd(pkg_base::base_item::s_count, 3);
    `checkd(pkg_base::base_const, 5);
    `checkd(pkg_base::base_derived, 8);
    pkg_base::base_counter = 9;
    `checkd(pkg_base::base_counter, 9);
    s = $sformatf("%p", base_itemp);
    `checkd(s.len() > 0, 1'b1);
    s = $sformatf("%p", printp);
    `checkd(s.len() > 0, 1'b1);
  endtask

  initial begin
    check_packet();
    check_inheritance();
    check_static();
    check_parameters();
    check_override();
    check_type_id();
    check_dtype_scope();
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
