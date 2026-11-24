// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// Test case 1
class uvm_reg_field;
  rand int m_value;
endclass

class reg_class;
  rand int m_value;
  rand uvm_reg_field _dummy;
  constraint _dummy_is_reg {_dummy.m_value == m_value;}
  function new();
    _dummy = new;
  endfunction
endclass

class block_class;
  rand reg_class m_r;
  function new();
    m_r = new;
  endfunction
endclass

class tb_test;
  virtual task run_phase(int phase);
    block_class regmodel;
    regmodel = new;
    // verilator lint_off IGNOREDRETURN
    void'(regmodel.randomize() with {m_r.m_value == 32'hA5;});
    // verilator lint_on IGNOREDRETURN
    if (regmodel.m_r.m_value != 32'hA5) $stop;
  endtask
endclass


// Test case 2
class axi_agent_config;
   rand bit r_ready_delays;
   constraint r_ready_delays_c {
      r_ready_delays == 0;
   }
endclass

class axi_env_config;
   rand axi_agent_config   axim_agt_cfg;
   function new();
      axim_agt_cfg = new;
   endfunction
endclass

class axi_base_test;
  axi_env_config axi_env_cfg;
  virtual function void build_phase();
    configure_axi_env();
  endfunction
  function void configure_axi_env();
    axi_env_cfg = new;
  endfunction
endclass

class axi_wrap_test extends axi_base_test;
  function void configure_axi_env();
    void'(axi_env_cfg.randomize());
  endfunction
endclass


// Test case 3: rand member inherited from the base class
class sub_cfg;
  rand bit g;
  constraint c {g == 1;}
endclass

class base_cfg;
  rand sub_cfg s;
  function new();
    s = new;
  endfunction
endclass

class derived_cfg extends base_cfg;
endclass

// A rand class member whose constraint follows a value given at construction
class goal_leaf;
  rand bit [6:0] v;
  bit [6:0] goal;
  constraint c {v == goal;}
  function new(bit [6:0] g);
    goal = g;
  endfunction
endclass

class goal_base;
  rand goal_leaf x = new(5);
endclass

class goal_inh extends goal_base;
endclass

class goal_hider extends goal_base;
  rand goal_leaf x = new(7);
endclass

class goal_inh_holder;
  rand goal_inh d = new;
endclass

class goal_hider_holder;
  rand goal_hider d = new;
endclass

// Test: constraints of a rand class member that a nested rand member inherits
task automatic test_inherited;
  goal_inh_holder h = new;
  int randomize_result;
  repeat (10) begin
    h.d.x.v = 0;
    randomize_result = h.randomize();
    `checkd(randomize_result, 1);
    `checkd(h.d.x.v, 5);
  end
endtask

// Test: rand class members hiding inherited ones of their name, with a constraint of the same
// name or another, checked through base class handles
class hide_same_leaf;
  rand bit [6:0] v;
  constraint c {v == 7;}
endclass

class hide_other_leaf;
  rand bit [6:0] v;
  constraint c_other {v == 9;}
endclass

class hide_same extends goal_base;
  rand hide_same_leaf x = new;
endclass

class hide_other extends goal_base;
  rand hide_other_leaf x = new;
endclass

class hide_holder;
  rand hide_same same = new;
  rand hide_other other = new;
endclass

task automatic test_hidden_nested;
  hide_holder hh = new;
  goal_base b;
  int randomize_result;
  repeat (10) begin
    randomize_result = hh.randomize();
    `checkd(randomize_result, 1);
    `checkd(hh.same.x.v, 7);
    b = hh.same;
    `checkd(b.x.v, 5);
    `checkd(hh.other.x.v, 9);
    b = hh.other;
    `checkd(b.x.v, 5);
  end
endtask

// Test: hidden rand class members of the randomized class itself, with the base class also
// randomized
task automatic test_hidden_top;
  goal_base gb = new;
  hide_same hs = new;
  hide_other ho = new;
  goal_base b;
  int randomize_result;
  repeat (10) begin
    randomize_result = gb.randomize();
    `checkd(randomize_result, 1);
    `checkd(gb.x.v, 5);
    randomize_result = hs.randomize();
    `checkd(randomize_result, 1);
    `checkd(hs.x.v, 7);
    b = hs;
    `checkd(b.x.v, 5);
    randomize_result = ho.randomize();
    `checkd(randomize_result, 1);
    `checkd(ho.x.v, 9);
    b = ho;
    `checkd(b.x.v, 5);
  end
endtask

// Test: hidden rand members two rand class handles below the randomized object
class deep_mid;
  rand goal_hider d = new;
endclass

class deep_top;
  rand deep_mid m = new;
endclass

task automatic test_hidden_deep;
  deep_top t = new;
  goal_base b;
  int randomize_result;
  repeat (10) begin
    randomize_result = t.randomize();
    `checkd(randomize_result, 1);
    `checkd(t.m.d.x.v, 7);
    b = t.m.d;
    `checkd(b.x.v, 5);
  end
endtask

// Test: hidden rand scalar members of the randomized class
class scalar_base;
  rand bit [6:0] x;
  constraint c_base {x < 50;}
endclass

class scalar_hider extends scalar_base;
  rand bit [6:0] x;
  constraint c_hider {x > 40;}
endclass

class randc_base;
  randc bit [1:0] x;
  constraint c_base {x != 3;}
endclass

class randc_hider extends randc_base;
  randc bit [1:0] x;
  constraint c_hider {x != 0;}
endclass

class soft_base;
  rand bit [6:0] x;
  constraint c_base {soft x == 5;}
endclass

class soft_hider extends soft_base;
  rand bit [6:0] x;
  constraint c_hider {
    soft x == 7;
    disable soft x;
    x == 9;
  }
endclass

task automatic test_hidden_scalar;
  scalar_hider d = new;
  scalar_base b = d;
  randc_hider rd = new;
  randc_base rb = rd;
  soft_hider sd = new;
  soft_base sb = sd;
  int randomize_result;
  int seen_hider = 0;
  int seen_base = 0;
  repeat (20) begin
    randomize_result = d.randomize();
    `checkd(randomize_result, 1);
    `checkd(d.x > 40, 1);
    `checkd(b.x < 50, 1);
    randomize_result = sd.randomize();
    `checkd(randomize_result, 1);
    `checkd(sd.x, 9);
    `checkd(sb.x, 5);
  end
  // Each randc variable takes all of its three allowed values in three calls
  repeat (3) begin
    randomize_result = rd.randomize();
    `checkd(randomize_result, 1);
    seen_hider = seen_hider | (1 << rd.x);
    seen_base = seen_base | (1 << rb.x);
  end
  `checkd(seen_hider, 'b1110);
  `checkd(seen_base, 'b0111);
endtask

// Test: hidden rand array members of the randomized class, of each array kind, and a hidden
// rand member of the elements of an array
class array_leaf_base;
  rand bit [6:0] v;
endclass

class array_leaf extends array_leaf_base;
  rand bit [6:0] v;
endclass

class array_base;
  rand bit [6:0] fixed[2];
  rand bit [6:0] dyn[];
  rand bit [6:0] que[$];
  rand bit [6:0] assoc[int];
  rand bit [2:0] uniq[3];
  rand array_leaf handles[2];
  constraint c_base {
    foreach (fixed[i]) fixed[i] == 5;
    dyn.size() == 2;
    foreach (dyn[i]) dyn[i] == 5;
    que.size() == 2;
    foreach (que[i]) que[i] == 5;
    foreach (assoc[i]) assoc[i] == 5;
    unique {uniq};
    foreach (uniq[i]) uniq[i] < 3;
    foreach (handles[i]) handles[i].v == 5;
  }
  function new;
    assoc[1] = 0;
    foreach (handles[i]) handles[i] = new;
  endfunction
endclass

class array_hider extends array_base;
  rand bit [6:0] fixed[2];
  rand bit [6:0] dyn[];
  rand bit [6:0] que[$];
  rand bit [6:0] assoc[int];
  rand bit [2:0] uniq[3];
  rand array_leaf handles[2];
  constraint c_hider {
    foreach (fixed[i]) fixed[i] == 7;
    dyn.size() == 3;
    foreach (dyn[i]) dyn[i] == 7;
    que.size() == 3;
    foreach (que[i]) que[i] == 7;
    foreach (assoc[i]) assoc[i] == 7;
    unique {uniq};
    foreach (uniq[i]) uniq[i] >= 5;
    foreach (handles[i]) handles[i].v == 7;
  }
  function new;
    assoc[2] = 0;
    foreach (handles[i]) handles[i] = new;
  endfunction
endclass

task automatic test_hidden_array;
  array_hider d = new;
  array_base b = d;
  array_leaf_base leaf_base = d.handles[0];
  int randomize_result;
  int leaf_base_changed = 0;
  leaf_base.v = 3;
  repeat (10) begin
    randomize_result = d.randomize();
    `checkd(randomize_result, 1);
    `checkd(d.fixed[1], 7);
    `checkd(b.fixed[1], 5);
    `checkd(d.dyn.size(), 3);
    `checkd(d.dyn[2], 7);
    `checkd(b.dyn.size(), 2);
    `checkd(b.dyn[1], 5);
    `checkd(d.que.size(), 3);
    `checkd(d.que[2], 7);
    `checkd(b.que.size(), 2);
    `checkd(b.que[1], 5);
    `checkd(d.assoc[2], 7);
    `checkd(b.assoc[1], 5);
    `checkd(d.uniq[0] >= 5 && d.uniq[0] != d.uniq[1] && d.uniq[1] != d.uniq[2], 1);
    `checkd(b.uniq[0] < 3 && b.uniq[0] != b.uniq[1] && b.uniq[1] != b.uniq[2], 1);
    `checkd(d.handles[1].v, 7);
    `checkd(b.handles[1].v, 5);
    if (leaf_base.v != 3) leaf_base_changed = 1;
  end
  `checkd(leaf_base_changed, 1);
endtask

// Test: hidden rand unpacked struct members of the randomized class, also in arrays
typedef struct {rand bit [6:0] f;} hidden_struct_t;

class struct_base;
  rand hidden_struct_t s;
  rand hidden_struct_t sa[2];
  constraint c_base {
    s.f == 5;
    foreach (sa[i]) sa[i].f == 5;
  }
endclass

class struct_hider extends struct_base;
  rand hidden_struct_t s;
  rand hidden_struct_t sa[2];
  constraint c_hider {
    s.f == 7;
    foreach (sa[i]) sa[i].f == 7;
  }
endclass

task automatic test_hidden_struct;
  struct_hider d = new;
  struct_base b = d;
  int randomize_result;
  repeat (10) begin
    randomize_result = d.randomize();
    `checkd(randomize_result, 1);
    `checkd(d.s.f, 7);
    `checkd(b.s.f, 5);
    `checkd(d.sa[1].f, 7);
    `checkd(b.sa[1].f, 5);
  end
endtask

// Test: hidden rand enum members of the randomized class, of other enum types
typedef enum bit [2:0] {
  BASE_E1 = 1,
  BASE_E2 = 2
} base_enum_t;

typedef enum bit [2:0] {
  HIDER_E5 = 5,
  HIDER_E6 = 6
} hider_enum_t;

class enum_base;
  rand base_enum_t e;
endclass

class enum_hider extends enum_base;
  rand hider_enum_t e;
  constraint c {
    e != HIDER_E5;
    super.e != BASE_E1;
  }
endclass

class enum_inline_hider extends enum_base;
  rand hider_enum_t e;
endclass

task automatic test_hidden_enum;
  enum_hider d = new;
  enum_base b = d;
  enum_inline_hider di = new;
  int randomize_result;
  repeat (10) begin
    randomize_result = d.randomize();
    `checkd(randomize_result, 1);
    `checkd(d.e, HIDER_E6);
    `checkd(b.e, BASE_E2);
    randomize_result = di.randomize() with {e != HIDER_E5;};
    `checkd(randomize_result, 1);
    `checkd(di.e, HIDER_E6);
  end
endtask

// Test: a constraint overriding one of the same name, in an object a nested rand member inherits
class ovr_leaf_base;
  rand bit [6:0] v;
  constraint c {v == 3;}
endclass

class ovr_leaf extends ovr_leaf_base;
  constraint c {v == 6;}
endclass

class ovr_base;
  rand ovr_leaf leaf = new;
endclass

class ovr_member extends ovr_base;
endclass

class ovr_holder;
  rand ovr_member m = new;
endclass

task automatic test_override;
  ovr_holder oh = new;
  int randomize_result;
  repeat (10) begin
    randomize_result = oh.randomize();
    `checkd(randomize_result, 1);
    `checkd(oh.m.leaf.v, 6);
  end
endtask

// Test: null rand class members, inherited, hidden and hiding, leave the others randomized
typedef struct {rand bit [2:0] a;} null_struct_t;

class null_struct_leaf;
  rand null_struct_t s;
  constraint c {s.a == 3;}
endclass

class null_struct_base;
  rand null_struct_leaf y = new;
endclass

class null_struct_inh extends null_struct_base;
endclass

class null_struct_holder;
  rand null_struct_inh d = new;
endclass

task automatic test_null_members;
  goal_inh_holder hi = new;
  goal_hider_holder hh = new;
  goal_hider top = new;
  null_struct_holder hs = new;
  goal_base b;
  goal_leaf old;
  null_struct_leaf old_struct;
  int randomize_result;
  randomize_result = hi.randomize();
  `checkd(randomize_result, 1);
  old = hi.d.x;
  hi.d.x = null;
  old.v = 0;
  randomize_result = hs.randomize();
  `checkd(randomize_result, 1);
  `checkd(hs.d.y.s.a, 3);
  old_struct = hs.d.y;
  hs.d.y = null;
  old_struct.s.a = 0;
  b = hh.d;
  b.x = null;
  top.x = null;
  b = top;
  repeat (10) begin
    randomize_result = hi.randomize();
    `checkd(randomize_result, 1);
    `checkd(hi.d.x == null, 1);
    `checkd(old.v, 0);
    randomize_result = hh.randomize();
    `checkd(randomize_result, 1);
    `checkd(hh.d.x.v, 7);
    randomize_result = top.randomize();
    `checkd(randomize_result, 1);
    `checkd(top.x == null, 1);
    `checkd(b.x.v, 5);
    randomize_result = hs.randomize();
    `checkd(randomize_result, 1);
    `checkd(old_struct.s.a, 0);
  end
endtask

// Test: rand class members, inherited and hidden, replaced by other objects between calls
task automatic test_replaced_members;
  goal_inh_holder hi = new;
  goal_hider_holder hh = new;
  goal_base b = hh.d;
  goal_leaf old_inherited;
  goal_leaf old_hidden;
  int randomize_result;
  randomize_result = hi.randomize();
  `checkd(randomize_result, 1);
  randomize_result = hh.randomize();
  `checkd(randomize_result, 1);
  repeat (5) begin
    old_inherited = hi.d.x;
    old_hidden = b.x;
    hi.d.x = new(9);
    b.x = new(11);
    old_inherited.v = 0;
    old_hidden.v = 0;
    randomize_result = hi.randomize();
    `checkd(randomize_result, 1);
    `checkd(hi.d.x.v, 9);
    `checkd(old_inherited.v, 0);
    randomize_result = hh.randomize();
    `checkd(randomize_result, 1);
    `checkd(b.x.v, 11);
    `checkd(hh.d.x.v, 7);
    `checkd(old_hidden.v, 0);
  end
endtask

// Test: a static rand class member inherited by a nested rand member, with rand_mode off
class static_handle_leaf;
  rand bit [6:0] v;
  constraint c {v == 5;}
endclass

class static_handle_base;
  static rand static_handle_leaf x = new;
endclass

class static_handle_inh extends static_handle_base;
endclass

class static_handle_holder;
  rand static_handle_inh d = new;
  rand bit [6:0] y;
  constraint c {y == 9;}
endclass

task automatic test_static_inherited;
  static_handle_holder h = new;
  static_handle_base b = h.d;
  int randomize_result;
  b.x.v = 3;
  b.x.rand_mode(0);
  repeat (5) begin
    randomize_result = h.randomize();
    `checkd(randomize_result, 1);
    `checkd(b.x.v, 3);
    `checkd(h.y, 9);
  end
endtask

// Test: rand_mode of a hidden rand class member and constraint_mode in its object, also of a
// static constraint
class static_leaf;
  rand bit [6:0] v;
  static constraint c {v == 5;}
endclass

class static_hider extends goal_base;
  rand static_leaf x = new;
endclass

class static_holder;
  rand static_hider d = new;
endclass

task automatic test_hidden_modes;
  goal_hider_holder h = new;
  goal_base b = h.d;
  int randomize_result;
  b.x.v = 3;
  b.x.rand_mode(0);
  repeat (10) begin
    randomize_result = h.randomize();
    `checkd(randomize_result, 1);
    `checkd(b.x.v, 3);
    `checkd(h.d.x.v, 7);
  end
  b.x.rand_mode(1);
  b.x.v.rand_mode(0);
  b.x.c.constraint_mode(0);
  repeat (10) begin
    randomize_result = h.randomize();
    `checkd(randomize_result, 1);
    `checkd(b.x.v, 3);
    `checkd(h.d.x.v, 7);
  end
  begin
    static_holder sh = new;
    sh.d.x.c.constraint_mode(0);
    repeat (10) begin
      randomize_result = sh.randomize() with {d.x.v == 9;};
      `checkd(randomize_result, 1);
      `checkd(sh.d.x.v, 9);
    end
    sh.d.x.c.constraint_mode(1);
    randomize_result = sh.randomize();
    `checkd(randomize_result, 1);
    `checkd(sh.d.x.v, 5);
  end
endtask

// Test: hidden and hiding rand class members referring to one object, with scalar and array
// members
class alias_leaf;
  rand bit [6:0] v;
endclass

class alias_base;
  rand alias_leaf x = new;
  constraint c_base {x.v < 50;}
endclass

class alias_hider extends alias_base;
  rand alias_leaf x;
  constraint c_hider {x.v > 40;}
endclass

class alias_holder;
  rand alias_hider d = new;
endclass

class alias_array_leaf;
  rand bit [6:0] a[2];
endclass

class alias_array_base;
  rand alias_array_leaf x = new;
  constraint c_base {x.a[0] == 1;}
endclass

class alias_array_hider extends alias_array_base;
  rand alias_array_leaf x;
  constraint c_hider {x.a[0] == 2;}
endclass

class alias_array_holder;
  rand alias_array_hider d = new;
endclass

task automatic test_hidden_alias;
  alias_holder h = new;
  alias_base b = h.d;
  alias_array_holder ah = new;
  alias_array_base ab = ah.d;
  int randomize_result;
  h.d.x = b.x;
  repeat (20) begin
    randomize_result = h.randomize();
    `checkd(randomize_result, 1);
    `checkd(b.x.v > 40 && b.x.v < 50, 1);
  end
  // One array cannot hold both values
  ah.d.x = ab.x;
  randomize_result = ah.randomize();
  `checkd(randomize_result, 0);
endtask

// Test: an inline constraint on a hiding member, with the hidden member's own constraint
class inline_leaf;
  rand bit [6:0] v;
endclass

class inline_hider extends goal_base;
  rand inline_leaf x = new;
endclass

class inline_holder;
  rand inline_hider d = new;
endclass

task automatic test_hidden_inline;
  inline_holder h = new;
  goal_base b = h.d;
  int randomize_result;
  repeat (10) begin
    randomize_result = h.randomize() with {d.x.v == 9;};
    `checkd(randomize_result, 1);
    `checkd(h.d.x.v, 9);
    `checkd(b.x.v, 5);
  end
endtask

// Test: solve-before on hiding rand members: a nested one, scalars, structs and an array size
class order_base;
  bit [2:0] x = 3'd7;
endclass

class order_hider extends order_base;
  rand bit [2:0] x;
endclass

class order_holder;
  rand order_hider d = new;
  rand bit [14:0] y;
  constraint c_order {solve d.x before y;}
  constraint c {
    d.x < 3'd2;
    if (d.x == 0) y == 0;
  }
endclass

typedef struct {rand bit [2:0] x;} order_struct_t;

class order_struct;
  rand order_struct_t s;
  rand bit [14:0] y;
  constraint c_order {solve s.x before y;}
  constraint c {
    s.x < 3'd2;
    if (s.x == 0) y == 0;
  }
endclass

class order_size_base;
  rand bit [6:0] a[];
  constraint c_base {a.size() < 4;}
endclass

class order_size extends order_size_base;
  rand bit [6:0] a[];
  rand bit [14:0] y;
  constraint c_order {solve a.size before y;}
  constraint c {
    a.size() < 2;
    if (a.size() == 0) y == 0;
  }
endclass

typedef struct {rand bit [2:0] x;} order_inner_t;
typedef struct {rand order_inner_t in;} order_outer_t;

class order_nested_base;
  rand order_outer_t s;
  constraint c_base {s.in.x == 7;}
endclass

class order_nested extends order_nested_base;
  rand order_outer_t s;
  rand bit [14:0] y;
  constraint c_order {solve s.in.x before y;}
  constraint c {
    s.in.x < 3'd2;
    if (s.in.x == 0) y == 0;
  }
endclass

class order_scalar extends order_base;
  rand bit [2:0] x;
  rand bit [14:0] y;
  constraint c_order {solve x before y;}
  constraint c {
    x < 3'd2;
    if (x == 0) y == 0;
  }
endclass

task automatic test_hidden_order;
  order_holder h = new;
  order_scalar s = new;
  order_struct st = new;
  order_size sz = new;
  order_nested ns = new;
  order_nested_base nsb = ns;
  int randomize_result;
  int zeros = 0;
  int scalar_zeros = 0;
  int struct_zeros = 0;
  int size_zeros = 0;
  int nested_zeros = 0;
  repeat (128) begin
    randomize_result = h.randomize();
    `checkd(randomize_result, 1);
    if (h.d.x == 0) zeros = zeros + 1;
    randomize_result = s.randomize();
    `checkd(randomize_result, 1);
    if (s.x == 0) scalar_zeros = scalar_zeros + 1;
    randomize_result = st.randomize();
    `checkd(randomize_result, 1);
    if (st.s.x == 0) struct_zeros = struct_zeros + 1;
    randomize_result = sz.randomize();
    `checkd(randomize_result, 1);
    if (sz.a.size() == 0) size_zeros = size_zeros + 1;
    randomize_result = ns.randomize();
    `checkd(randomize_result, 1);
    `checkd(nsb.s.in.x, 7);
    if (ns.s.in.x == 0) nested_zeros = nested_zeros + 1;
  end
  // With the ordering, x is 0 in about half of the calls, else almost never
  `checkd(zeros > 30 && zeros < 98, 1);
  `checkd(scalar_zeros > 30 && scalar_zeros < 98, 1);
  `checkd(struct_zeros > 30 && struct_zeros < 98, 1);
  `checkd(size_zeros > 30 && size_zeros < 98, 1);
  `checkd(nested_zeros > 30 && nested_zeros < 98, 1);
endtask

// Test: hiding members whose names, joined with their classes' names, would be alike
class like_root;
  rand goal_leaf _x = new(1);
  rand goal_leaf x = new(2);
endclass

class like_a extends like_root;
  rand goal_leaf _x = new(3);
endclass

class like_a_ extends like_a;
  rand goal_leaf x = new(4);
endclass

class like_holder;
  rand like_a_ d = new;
endclass

task automatic test_hidden_like_names;
  like_holder h = new;
  like_root r = h.d;
  like_a a = h.d;
  int randomize_result;
  repeat (10) begin
    randomize_result = h.randomize();
    `checkd(randomize_result, 1);
    `checkd(r._x.v, 1);
    `checkd(r.x.v, 2);
    `checkd(a._x.v, 3);
    `checkd(h.d.x.v, 4);
  end
endtask

// Test: hiding members in classes of one name in different scopes
package same_p0;
  class leaf;
    rand bit [6:0] v;
    bit [6:0] goal;
    constraint c {v == goal;}
    function new(bit [6:0] g);
      goal = g;
    endfunction
  endclass
  class D;
    rand leaf x = new(1);
  endclass
endpackage

package same_p1;
  class D extends same_p0::D;
    rand same_p0::leaf x = new(2);
  endclass
endpackage

package same_p2;
  class D extends same_p1::D;
    rand same_p0::leaf x = new(3);
  endclass
endpackage

class D extends same_p2::D;
  rand same_p0::leaf x = new(4);
endclass

class same_holder;
  rand D d = new;
endclass

task automatic test_hidden_same_class_names;
  same_holder h = new;
  same_p0::D d0 = h.d;
  same_p1::D d1 = h.d;
  same_p2::D d2 = h.d;
  int randomize_result;
  repeat (10) begin
    randomize_result = h.randomize();
    `checkd(randomize_result, 1);
    `checkd(d0.x.v, 1);
    `checkd(d1.x.v, 2);
    `checkd(d2.x.v, 3);
    `checkd(h.d.x.v, 4);
  end
endtask

module t_constraint_global_nested_member;
  initial begin
    tb_test tb;
    axi_wrap_test axi_t;
    derived_cfg d;

    tb = new;
    tb.run_phase(0);

    axi_t = new();
    axi_t.build_phase();

    d = new;
    repeat (20) begin
      if (d.randomize() != 1) $stop;
      if (d.s.g != 1) $stop;
    end

    test_inherited();
    test_hidden_nested();
    test_hidden_top();
    test_hidden_deep();
    test_hidden_scalar();
    test_hidden_array();
    test_hidden_struct();
    test_hidden_enum();
    test_override();
    test_null_members();
    test_replaced_members();
    test_static_inherited();
    test_hidden_modes();
    test_hidden_alias();
    test_hidden_inline();
    test_hidden_order();
    test_hidden_like_names();
    test_hidden_same_class_names();

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
