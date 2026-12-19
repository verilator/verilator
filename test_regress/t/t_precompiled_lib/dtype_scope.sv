// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package pkg_base;
  typedef enum int {
    BASE_ZERO = 0,
    BASE_ONE = 1
  } base_e;

  typedef struct packed {
    logic [3:0] nib;
    base_e kind;
  } base_packed_t;

  typedef struct {
    base_packed_t hdr;
    int len;
  } base_unpacked_t;

  typedef union packed {
    logic [35:0] raw;
    base_packed_t fields;
  } base_union_t;

  typedef base_e base_alias_e;

  int base_counter = 7;

  const int base_const = 5;
  const int base_derived = base_counter + 1;

  class base_item;
    typedef enum {
      ITEM_IDLE,
      ITEM_BUSY
    } item_state_e;
    typedef struct packed {logic [7:0] id;} item_hdr_t;

    static int s_count = 3;

    item_state_e m_state;
    item_hdr_t m_hdr;
    base_e m_kind;

    int m_by_state[item_state_e];

    function item_state_e get_state();
      return m_state;
    endfunction
    function void set_hdr(item_hdr_t hdr);
      m_hdr = hdr;
    endfunction
    function base_e get_kind();
      return m_kind;
    endfunction
  endclass

endpackage

// Two packages declaring the same type name: a reference must name the right one
package pkg_a;

  typedef enum {
    COMMON_A0,
    COMMON_A1
  } common_e;
  typedef struct packed {logic [1:0] sel;} common_t;

  typedef pkg_base::base_e a_base_e;

  class a_user;
    common_e m_common;
    pkg_base::base_e m_base;
    pkg_base::base_packed_t m_base_struct;
    pkg_base::base_union_t m_base_union;
    pkg_base::base_item::item_state_e m_item_state;
    a_base_e m_alias;

    int m_by_base[pkg_base::base_e];

    function pkg_base::base_e get_base();
      return m_base;
    endfunction
  endclass

endpackage

package pkg_b;
  import pkg_a::*;

  typedef enum {
    COMMON_B0,
    COMMON_B1
  } common_e;
  typedef struct packed {logic [1:0] sel;} common_t;

  class b_user;
    common_e m_mine;
    pkg_a::common_e m_theirs;
    common_t m_mine_s;
    pkg_a::common_t m_theirs_s;

    function pkg_a::common_e get_theirs();
      return m_theirs;
    endfunction
  endclass

endpackage

// Types nested in parameterized classes, distinct per specialization
package pkg_param;

  class simple_item;
    int m_v;
  endclass

  class other_item;
    int m_v;
  endclass

  class vec_holder #(
      int WIDTH = 8
  );
    typedef enum {
      VEC_LO,
      VEC_HI
    } vec_e;
    typedef struct packed {logic [WIDTH-1:0] data;} vec_t;
    vec_e m_sel;
    vec_t m_data;
    function vec_e sel();
      return m_sel;
    endfunction
  endclass

  class seq_holder #(
      type T = simple_item
  );
    typedef enum {
      SEQ_PARENT,
      SEQ_ROOT
    } seq_parent_e;
    typedef struct packed {logic [1:0] mode;} seq_cfg_t;
    seq_parent_e m_parent;
    seq_cfg_t m_cfg;
    T m_item;
    function seq_parent_e parent();
      return m_parent;
    endfunction
  endclass

  class outer_holder #(
      type T = seq_holder#(simple_item)
  );
    typedef enum {
      OUTER_A,
      OUTER_B
    } outer_e;
    outer_e m_o;
    T m_inner;
  endclass

endpackage

// Nested types named through a specialization, from outside the class
package pkg_use;
  import pkg_param::*;

  class using_nested;
    pkg_param::vec_holder #(16)::vec_e m_vec_sel;
    pkg_param::vec_holder #(16)::vec_t m_vec_data;

    pkg_param::seq_holder #(pkg_param::other_item)::seq_parent_e m_parent;
    pkg_param::seq_holder #(pkg_param::other_item)::seq_cfg_t m_cfg;

    pkg_param::outer_holder #(pkg_param::seq_holder #(pkg_param::simple_item))::outer_e m_outer;

    function pkg_param::seq_holder#(pkg_param::other_item)::seq_parent_e get_parent();
      return m_parent;
    endfunction
  endclass

endpackage

// Nested classes: two levels of '::' scope
package pkg_nest;

  class outer;
    typedef enum {
      OUT_X,
      OUT_Y
    } outer_e;

    class inner;
      typedef enum {
        IN_P,
        IN_Q
      } inner_e;
      typedef struct packed {logic b;} inner_t;
      inner_e m_i;
      outer_e m_o;
      function inner_e get();
        return m_i;
      endfunction
    endclass

    inner m_inner;
  endclass

  class nest_user;
    outer::outer_e m_o;
    outer::inner::inner_e m_i;
    outer::inner::inner_t m_s;
  endclass

endpackage

// Inheritance: a base class's nested type is reachable unqualified in a derived
package pkg_inherit;

  class base_cls;
    typedef enum {
      B_ONE,
      B_TWO
    } base_e;
    typedef struct packed {logic [2:0] v;} base_t;
    base_e m_b;
    base_t m_s;
  endclass

  class derived_cls extends base_cls;
    base_e m_from_base;
    base_t m_s_from_base;
    typedef struct packed {logic [2:0] v;} derived_t;
    derived_t m_d;
    function base_e get_base_e();
      return m_from_base;
    endfunction
  endclass

  class other_cls;
    base_cls::base_e m_b;
  endclass

endpackage

// Anonymous types: no name to reference, so they print structurally
package pkg_anon;
  // verilator lint_off UNPACKED
  enum {
    ANON_A,
    ANON_B
  } anon_var;
  struct packed {logic [1:0] f;} anon_struct_var;
  // verilator lint_on UNPACKED
endpackage
