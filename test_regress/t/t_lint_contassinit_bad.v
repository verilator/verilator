// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Zhi QU
// SPDX-License-Identifier: CC0-1.0

interface decoupled_ifc;
  logic ready;
endinterface

module t (
    output wire out
);

  logic a = 1'b0;  // declaration initialization
  assign a = 1'b1;  // continuous assignment

  assign out = a;

  // OK as two different instances
  decoupled_ifc ifc_in ();
  decoupled_ifc ifc_out ();
  initial ifc_out.ready = 0;
  assign ifc_in.ready = ifc_out.ready;

  typedef struct {
    logic val1;
    logic val2;
    logic arr[2];
  } str_t;

  // OK as different members of an unpacked struct (IEEE 1800-2023 6.5)
  str_t str_ok;
  initial str_ok.val1 = 1'b0;
  assign str_ok.val2 = 1'b1;

  // The same member of an unpacked struct
  str_t str_same;
  initial str_same.val1 = 1'b0;  // initial block assignment
  assign str_same.val1 = 1'b1;  // continuous assignment

  // Elements of an array member are not tracked separately
  str_t str_elem;
  initial str_elem.arr[0] = 1'b0;  // initial block assignment
  assign str_elem.arr[1] = 1'b1;  // continuous assignment

endmodule
