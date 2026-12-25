// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Urja Sheth
// SPDX-License-Identifier: CC0-1.0

// Force whose RHS is a function-local variable, with no DPI involved

`define stop $stop
`define checkh(gotv, expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);

module t;
  wire [2:0] x;
  assign x = 3'b101;

  /* verilator lint_off IMPURE */
  function void force_x(input bit [2:0] v); /*verilator no_inline_task*/
    force x = v;
  endfunction
  /* verilator lint_on IMPURE */

  initial begin
    #1;
    `checkh(x, 3'd5);
    force_x(3'd6);
    #1;
    `checkh(x, 3'd6);
    release x;
    #1;
    `checkh(x, 3'd5);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
