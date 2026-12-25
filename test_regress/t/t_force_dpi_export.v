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
    output wire [2:0] xf /*verilator forceable*/,
    output wire [2:0] xs,
    output wire [2:0] xp,
    output wire [2:0] xc,
    output wire [2:0] xk,
    output wire [2:0] yn
);
  reg y;
  reg [2:0] ni_x;
  reg ni_y;
  assign x = 3'b101;
  assign xn = 3'b101;
  assign xf = 3'b101;
  assign xs = 3'b101;
  assign xp = 3'b101;
  assign xc = 3'b101;
  assign xk = 3'b101;
  assign z = 3'b101;
  assign y_out = y;
  assign yn = xn;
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
    release xs;
    release xp;
    release xc;
    release xk;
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


    // Static function with a local RHS
  export "DPI-C" function set_force_static;
  function static void set_force_static(input bit [2:0] value);
    force xs = value;
  endfunction

  // Part-select LHS with a local RHS
  export "DPI-C" function set_force_part;
  function void set_force_part(input bit [1:0] value);
    force xp[2:1] = value;
  endfunction

  // Export -> callee -> callee, force in the innermost
  /* verilator lint_off IMPURE */
  function void chain_h(input bit [2:0] v); /*verilator no_inline_task*/
    force xc = v;
  endfunction
  function void chain_g(input bit [2:0] v); /*verilator no_inline_task*/
    chain_h(v);
  endfunction
  /* verilator lint_on IMPURE */
  export "DPI-C" function set_force_chain;
  function void set_force_chain(input bit [2:0] value);
    chain_g(value);
  endfunction

  // Constant RHS in a callee (reviewer's second example)
  /* verilator lint_off IMPURE */
  function void const_g(); /*verilator no_inline_task*/
    force xk = 3'd3;
  endfunction
  /* verilator lint_on IMPURE */
  export "DPI-C" function set_force_const;
  function void set_force_const();
    const_g();
  endfunction
endmodule
