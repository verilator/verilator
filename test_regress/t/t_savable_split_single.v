// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  sub s();

  initial begin
    $display("*-* All Finished *-*\n");
    $finish;
  end
endmodule

module sub;
  /*verilator no_inline_module*/
  int x /*verilator public_flat_rw*/;
endmodule
