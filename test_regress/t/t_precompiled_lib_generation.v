// DESCRIPTION: Verilator: svSignature/svTypedefName/svContainerOf coverage for --lib
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

typedef int unit_q_t[$];

package enum_pkg;
  typedef enum int {
    BARE = 3,
    SV39 = 8
  } mode_e;
endpackage

package pkg;
  typedef enum {E0, E1} enum_t;
  typedef struct packed {logic [1:0] f;} str_t;
  typedef int pkg_q_t[$];

  class plain;
    typedef int cls_q_t[$];
    int m_v;
  endclass

  class alias_holder #(type TA = pkg_q_t, type TB = TA);
    TB m_b;
  endclass

  class many #(
    int  P  = 1,
    type TB = int,
    type TE = enum_t,
    type TS = str_t,
    type TC = plain,
    type TQ = pkg_q_t,
    type TP = pkg::pkg_q_t,
    type TK = plain::cls_q_t,
    type TU = unit_q_t
  );
    localparam type LT = int;
    int m_not_a_param;
    function void f(); endfunction
    TB m_b;
    TE m_e;
    TS m_s;
    TC m_c;
    TQ m_q;
    TP m_p;
    TK m_k;
    TU m_u;
    localparam int PP = P;
    typedef enum {M_LO, M_HI} many_e;
  endclass

  class node #(type T = node);
    T m_next;
  endclass

  class test extends node#(.T(int));
  endclass

  class refs;
    pkg2::pkg2_typedef m_a;
    pkg2::pkg2_class m_b;
  endclass

  virtual class extern_prototypes;
    local function void local_func;
    endfunction
    protected function void protected_func;
    endfunction
    pure virtual function int pure_virtual_func;
    virtual function int virtual_func;
      return 0;
    endfunction
    function void func_with_args(int i, logic b);
    endfunction
    static function void static_func;
    endfunction
  endclass

  class sched_cover;
    event m_ev;
    event m_ev_alias;
    static int m_x;

    task cover_all();
      m_ev_alias = m_ev;
      #0;
      @(m_ev);
      m_x <= 1;
    endtask
  endclass

  virtual class cons_pure;
    rand int m_p;
    pure constraint pure_c;
    pure static constraint pure_sc;
  endclass

  class cons_base;
    rand int m_a;
    rand int m_b;
    randc int m_rc;
    constraint plain_c { m_a > 0; }
    static constraint static_c { m_b > 0; }
    constraint :initial init_c { m_a < 100; }
    constraint :final final_c { m_b != 7; }
  endclass

  class cons_derived extends cons_base;
    constraint :extends init_c { m_a > 10; }
  endclass

  // No pre_randomize of its own, so super.pre_randomize() below adds an internal one
  class pre_base;
    rand int m_w;
  endclass

  class pre_derived extends pre_base;
    function void pre_randomize();
      super.pre_randomize();
    endfunction
  endclass

  parameter int PKG_PARAM = 4;
  int pkg_var = 3;

  function automatic int pkg_f(); return 2; endfunction

  typedef struct packed {int f;} s_t;
  s_t pkg_s;

  const int pkg_c = 3;

  class other_cls;
    static int s_other;
  endclass

  class escaped__char_param#(type T = int);
  endclass

  // Specialized with an enum item, named in the signature from the package declaring it
  class enum_param_cls #(enum_pkg::mode_e MODE = enum_pkg::BARE);
  endclass
  typedef enum_param_cls#(enum_pkg::SV39) enum_param_sv39_t;

  class qdef_cls;
    function void f(int q[$] = {});
    endfunction
    function void g(int d[] = {}, int q[$] = {1, 2}, int k[$] = '{1: 3, default: 4});
    endfunction
    function void enum_arg(enum_t e = E1);
    endfunction
  endclass

  class cg_cls;
    int m_v;
    covergroup cg;
      coverpoint m_v;
    endgroup
    function new();
      cg = new;
    endfunction
  endclass

  class cover_cls;
    static int s_mine;
    int        m_mine;
    int        m_plain;

    const int c_varref    = pkg_var;
    const int c_membersel = pkg_s.f;
    const int c_ftaskref  = pkg_f();
    const int c_plain     = 5;
    const int c_in_new;

    function new();
      this.c_in_new = 9;
      this.m_plain  = 7;
    endfunction

    function void f_formal(int a, int b = a);           endfunction
    function void f_member(int x = m_mine);             endfunction
    function void f_static(int x = s_mine);             endfunction
    function void f_pkgvar(int x = pkg_var);            endfunction
    function void f_other (int x = other_cls::s_other); endfunction
    function void f_param (int x = PKG_PARAM);          endfunction
    function void f_pkgc  (int x = pkg_c);              endfunction
  endclass

  class rand_cover;
    rand int m_r;
    function void seed(int s);
      this.srandom(s);
    endfunction
  endclass

  // Forces the specializations
  class user;
    many#(2) m_many2;
    many#(3) m_many3;
    many#(2)::many_e m_many_e;
    alias_holder#(pkg_q_t) m_alias_holder;
    node m_node;
    escaped__char_param#(int) m_escaped;
    escaped__char_param#(byte) m_escaped_byte;
  endclass

  class members;
    const int m_const = 1;
    local int m_local = 1;
    protected int m_protected = 1;
  endclass
endpackage

package pkg2;
  typedef int pkg2_typedef[$];

  class pkg2_class;
    function void enum_arg(pkg::enum_t e = pkg::E1);
    endfunction
  endclass
endpackage
