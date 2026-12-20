// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Urja Sheth
// SPDX-License-Identifier: CC0-1.0

module t (
    input wire set_a,
    input wire ni_trig,
    input wire [2:0] ni_fval,
    input wire ni_aval,
    output reg a,
    output wire [2:0] x,
    output wire [2:0] z,
    output wire y_out,
    output wire [2:0] ni_x_out,
    output wire ni_y_out,
    output wire [2:0] xn,
    output wire [2:0] xf /*verilator forceable*/
);
  reg y;
  reg [2:0] ni_x;
  reg ni_y;
  assign x = 3'b101;
  assign xn = 3'b101;
  assign xf = 3'b101;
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
    release xn;
    release xf;
  endfunction

  /* verilator lint_off IEEEMAYDEPRECATE */
  export "DPI-C" function set_assign;
  function void set_assign(input bit value);
    assign y = value & a;
  endfunction

  /* verilator lint_off IMPURE */
  function automatic void noinline_force(input bit [2:0] value);

    force ni_x = value;
  endfunction

  function automatic void noinline_assign(input bit value);

    assign ni_y = value;
  endfunction
  /* verilator lint_on IMPURE */
  /* verilator lint_on IEEEMAYDEPRECATE */

  always @(posedge ni_trig) begin
    noinline_force(ni_fval);
    noinline_assign(ni_aval);
  end

  export "DPI-C" function set_force_repeat;

  function void set_force_repeat(input bit [2:0] value);
    force x = value ^ (value >> 1);
  endfunction

  export "DPI-C" function set_force_nested;
  /* verilator lint_off IMPURE */
  function void nested_g(input bit [2:0] v); /*verilator no_inline_task*/
    force xn = v;
  endfunction
  /* verilator lint_on IMPURE */
  function void set_force_nested(input bit [2:0] value);
    nested_g(value);
  endfunction

  export "DPI-C" function set_force_forceable;
  function void set_force_forceable(input bit [2:0] value);
    force xf = value;
  endfunction
endmodule
