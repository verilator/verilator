// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Urja Sheth
// SPDX-License-Identifier: CC0-1.0

module t (
  input wire set_a,
  output reg a,
  output wire [2:0] x,
  output wire [2:0] z,
  output wire y_out,
  output wire [2:0] ni_x_out,
  output wire ni_y_out
);
  reg y;
  reg [2:0] ni_x;
  reg ni_y;
  assign x = 3'b101;
  assign z = 3'b101;
  assign y_out = y;
  assign ni_x_out = ni_x;
  assign ni_y_out = ni_y;
  always @* a = set_a;

  export "DPI-C" function set_force;
  function void set_force(input bit [2:0] value);
    force x = value;
  endfunction

  export "DPI-C" function set_force_mix;
  function void set_force_mix(input bit [2:0] value);
    force z = value & {3{a}};
  endfunction

  export "DPI-C" function release_forces;
  function void release_forces();
    release x;
    release z;
  endfunction

  /* verilator lint_off IEEEMAYDEPRECATE */
  export "DPI-C" function set_assign;
  function void set_assign(input bit value);
    assign y = value & a;
  endfunction

  function automatic void noinline_force(input bit [2:0] value);
    /* verilator no_inline_task */
    force ni_x = value & {3{a}};
  endfunction

  function automatic void noinline_assign(input bit value);
    /* verilator no_inline_task */
    assign ni_y = value & a;
  endfunction
  /* verilator lint_on IEEEMAYDEPRECATE */

  export "DPI-C" function call_noinline;
  function void call_noinline(input bit [2:0] fval, input bit aval);
    noinline_force(fval);
    noinline_assign(aval);
  endfunction
endmodule
