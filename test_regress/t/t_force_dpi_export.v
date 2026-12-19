// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Urjasheth20
// SPDX-License-Identifier: CC0-1.0

module t (
    input  wire set_a,
    output reg  a,
    output wire x,
    output wire y_out
);
    reg y;
    assign x = 1'b0;
    assign y_out = y;
    always @* a = set_a;

    export "DPI-C" function set_force;
    function void set_force(input bit value);
        force x = value;
    endfunction

    export "DPI-C" function release_force;
    function void release_force();
        release x;
    endfunction

    /* verilator lint_off IEEEMAYDEPRECATE */
    export "DPI-C" function set_assign;
    function void set_assign(input bit value);
        assign y = value & a;
    endfunction
    /* verilator lint_on IEEEMAYDEPRECATE */
endmodule
