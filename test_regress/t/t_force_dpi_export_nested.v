// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Urja Sheth
// SPDX-License-Identifier: CC0-1.0

// Only export forces in a callee (reached twice), so nothing else creates the DPI export trigger

module t (
    output wire [2:0] x,
    output wire [2:0] y
);
  assign x = 3'b101;
  assign y = x;

  export "DPI-C" function f;

  /* verilator lint_off IMPURE */
  function void k(input bit [2:0] v); /*verilator no_inline_task*/
    force x = v;
  endfunction
  function void g1(input bit [2:0] v); /*verilator no_inline_task*/
    k(v);
  endfunction
  function void g2(input bit [2:0] v); /*verilator no_inline_task*/
    k(v);
  endfunction
  /* verilator lint_on IMPURE */

  function void f(input bit [2:0] value);
    g1(value);
    g2(value);
  endfunction
endmodule
