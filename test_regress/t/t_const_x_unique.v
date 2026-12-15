// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: got=%x exp=%x\n", `__FILE__,`__LINE__, (gotv), (expv)); $stop; end while (0);
// verilog_format: on

module t;
  typedef bit [31:0] word_t;

  initial begin
    word_t a;
    word_t lhs_mask;
    word_t rhs_mask;
    a = $test$plusargs("flip") ? '0 : 32'h5555_5555;
    lhs_mask = word_t'(32'hxxxx_xxxx & (a ^ 32'h5555_5555));
    rhs_mask = word_t'((a ^ 32'h5555_5555) & 32'hxxxx_xxxx);
    `checkh(lhs_mask, 32'h0);
    `checkh(rhs_mask, 32'h0);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
