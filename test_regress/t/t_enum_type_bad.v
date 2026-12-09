// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2022 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package pkg;
  typedef enum logic [2:0] {
    PE_A,
    PE_B
  } pe_t;
  typedef enum logic [2:0] {
    PO_A,
    PO_B
  } po_t;
endpackage

module t;

  typedef enum {
    ZERO,
    ONE,
    TWO
  } e_t;

  typedef enum {
    THREE = 3,
    FOUR,
    FIVE
  } o_t;

  typedef struct packed {
    e_t m_e;
    o_t m_o;
  } struct_t;

  function automatic void output_int(output int status);
  endfunction

  function automatic void inout_int(inout int status);
  endfunction

  function automatic void ref_int(ref int status);
  endfunction

  function automatic void input_enum(input e_t status);
  endfunction

  function automatic void inout_enum(inout e_t status);
  endfunction

  function automatic void ref_enum(ref e_t status);
  endfunction

  initial begin
    e_t e;
    o_t o;
    struct_t str;
    int enum_int;

    e = ONE;
    e = $random() == 0 ? ONE : TWO;
    e = e_t'(1);
    e = e;

    e = 1;  // Bad
    o = e;  // Bad

    str.m_e = ONE;
    str.m_o = THREE;
    e = str.m_e;
    o = str.m_o;
    o = str.m_e;  // Bad

    o = e_t'(1);  // Bad

    e = e + 1;  // Bad
    e = int'(e);  // Bad
    e = (e == ONE);  // Bad
    o = e + 1;  // Bad
    e = o_t'(e);  // Bad
    e = e_t'(1) + 1;  // Bad
    o = e_t'(o_t'(e));  // Bad
    e = int'(o_t'(e));  // Bad

    output_int(e);
    inout_int(e);
    ref_int(e);

    input_enum(enum_int);
    inout_enum(enum_int);
    ref_enum(enum_int);
  end

  typedef enum bit [6:0] {
    BIT_A,
    BIT_B
  } bit_enum_t;
  typedef enum bit [6:0] {
    OTHER_A,
    OTHER_B
  } other_bit_enum_t;
  logic select;
  bit_enum_t bit_value;
  other_bit_enum_t other_value;
  bit [6:0] raw_value;

  always_comb begin
    other_value = select ? BIT_A : BIT_B;
    bit_value = select ? BIT_A : (select ? OTHER_A : OTHER_B);
    bit_value = select ? BIT_A : (select ? raw_value : raw_value);
    other_value = select ? BIT_A : (select ? OTHER_A : OTHER_B);
  end
<<<<<<< HEAD

  enum_ifc ifc ();
  pkg::pe_t port_pe;
  pkg::pe_t port_pe_ok;
  pkg::po_t port_po_in;
  pkg::po_t port_po_out;
  logic [2:0] port_raw;
  logic [2:0] port_raw_out;
  wire pkg::pe_t port_pe_net;
  wire [2:0] port_raw_net;

  port_int_out u_int_ifc (.o(ifc.st));  // Bad
  port_int_out u_int_enum (.o(port_pe));  // Bad
  port_enum_in u_in_int (.i(port_raw));  // Bad
  port_enum_in u_in_other (.i(port_po_in));  // Bad
  port_enum_out u_out_other (.o(port_po_out));  // Bad
  port_enum_inout u_inout_int (.io(port_raw_net));  // Bad
  port_enum_in u_in_ok (.i(port_pe_ok));
  port_enum_out u_out_ok (.o(port_pe_ok));
  port_enum_out u_out_int (.o(port_raw_out));
  port_enum_inout u_inout_ok (.io(port_pe_net));

  pkg::pe_t port_pe_arr[2];
  logic [2:0] port_raw_arr[2];

  port_int_out u_arr_int_out[1:0] (.o(port_pe_arr));  // Bad
  port_enum_in u_arr_in_int[1:0] (.i(port_raw_arr));  // Bad
  port_enum_in u_arr_in_ok[1:0] (.i(port_pe_arr));

  pkg::po_t port_po_arr[2];
  logic [5:0] port_raw_packed;

  port_enum_in u_arr_in_other[1:0] (.i(port_po_arr));  // Bad
  port_enum_in u_arr_in_packed[1:0] (.i(port_raw_packed));  // Bad

  pkg::pe_t port_pe_ref;
  logic [2:0] port_raw_ref;

  port_int_ref u_ref_enum (.r(port_pe_ref));  // Bad
  port_enum_ref u_ref_int (.r(port_raw_ref));  // Bad

  enum_ifc ifc_mp ();
  port_ifc_mp u_ifc_mp (.p(ifc_mp));
endmodule

interface enum_ifc;
  pkg::pe_t st;
  modport mp(output st);
endinterface

module port_ifc_mp (
    enum_ifc.mp p
);
  port_int_out u_int_mp (.o(p.st));  // Bad
endmodule

module port_int_ref (
    ref logic [2:0] r
);
endmodule

module port_enum_ref (
    ref pkg::pe_t r
);
endmodule

module port_int_out (
    output logic [2:0] o
);
  assign o = 3'd5;
endmodule

module port_enum_in (
    input pkg::pe_t i
);
endmodule

module port_enum_out (
    output pkg::pe_t o
);
  assign o = pkg::PE_A;
endmodule

module port_enum_inout (
    inout wire pkg::pe_t io
);
||||||| 822dc1e5a
=======

  // IEEE 1800-2023 6.22: each instance's typedef is a unique type
  sub #(.P(0)) sub_a ();
  sub #(.P(1)) sub_b ();
  initial sub_a.e = sub_b.e;  // Bad
endmodule

module sub #(
    parameter int P = 0
);
  typedef enum {A, B} en_t;
  en_t e;
>>>>>>> master
endmodule
