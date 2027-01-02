// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2024 Antmicro
// SPDX-License-Identifier: CC0-1.0

class Packet;
  rand int m_dyn_arr[];
  rand int m_queue[$];
  rand int m_unp_arr[10];
  rand struct {int y;} m_struct;
endclass

module t;
  initial begin
    automatic Packet p = new;
    p.m_dyn_arr[0].rand_mode(0);
    p.m_queue[$].rand_mode(0);
    p.m_unp_arr[0].rand_mode(0);
    p.m_struct.y.rand_mode(0);
  end

  GatedArrayMemberTest test ();
endmodule

typedef struct {rand bit [6:0] field;} nested_t;
typedef struct {
  rand bit [6:0] a[3];
  rand bit [6:0] b[3];
  rand nested_t entries[3];
  rand bit [6:0] dyn[];
  rand bit [6:0] queue[$];
  rand bit [6:0] assoc[int];
  rand nested_t inner;
} arr_field_t;

class GatedArrayMember;
  rand arr_field_t s;
  rand bit [1:0] idx;
  rand bit [6:0] value;
  constraint c_index {
    idx < 3;
    value == s.a[idx];
  }
  constraint c_nested {value == s.entries[idx].field;}
  constraint c_dyn {value == s.dyn[idx];}
  constraint c_queue {value == s.queue[idx];}
  constraint c_assoc {value == s.assoc[int'(idx)];}
  constraint c_whole {s.a == s.b;}
  rand bit same_z;
  function bit same(nested_t x, nested_t y);
    return x == y;
  endfunction
  constraint c_value {same_z == same(s.inner, s.entries[0]);}
  rand nested_t sq[$];
  constraint c_qindex {value == sq[s.inner.field].field;}
  static rand nested_t st;
  constraint c_static {value == st.field;}
endclass

class GatedSub;
  rand nested_t s;
endclass

class GatedSubHolder;
  rand GatedSub sub;
  rand bit [6:0] value;
  constraint c_sub {value == sub.s.field;}
endclass

class CondStructArg;
  rand nested_t a;
  rand nested_t b;
  rand bit [6:0] value;
  bit sel;
  function bit [6:0] get_field(nested_t v);
    return v.field;
  endfunction
  constraint c_cond {value == get_field(sel ? a : b);}
endclass

module GatedArrayMemberTest;
  initial begin
    automatic GatedArrayMember g = new;
    g.s.rand_mode(0);
    g.st.rand_mode(0);
    void'(g.randomize());
  end
  initial begin
    automatic GatedSubHolder h = new;
    h.sub.s.rand_mode(0);
    void'(h.randomize());
  end
  initial begin
    automatic CondStructArg c = new;
    void'(c.randomize());
  end
endmodule
