// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2024 Antmicro
// SPDX-License-Identifier: CC0-1.0

typedef struct {
  rand bit [6:0] arr[3];
  rand bit [6:0] brr[3];
} arr_field_t;

class GatedArrayMember;
  rand arr_field_t s;
  rand bit [1:0] idx;
  rand bit [6:0] y;
  constraint c_index {idx < 3; y == s.arr[idx];}
  constraint c_whole {s.arr == s.brr;}
endclass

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

  initial begin
    automatic GatedArrayMember g = new;
    void'(g.randomize(y, idx));
  end

  typedef struct {rand bit [6:0] tag;} tag_t;
  typedef struct {
    rand tag_t a[2];
    rand tag_t qa[$];
    rand bit [6:0] darr[];
    rand bit [6:0] aarr[bit];
  } rows_t;
  class FrozenRows;
    rand rows_t s;
    rand bit i;
    rand bit [6:0] y;
    constraint c {i == 1; y == s.a[i].tag;}
    constraint c_expr {y == s.a[~i].tag;}
    constraint c_queue {y == s.qa[i].tag;}
    constraint c_dyn {y == s.darr[i];}
    constraint c_assoc {y == s.aarr[i];}
  endclass

  initial begin
    automatic FrozenRows g = new;
    g.s.rand_mode(0);
    void'(g.randomize());
  end
endmodule
