// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  dpi_adder_pkg::adder a = new;
  int sum = 0;

  initial begin
    for (int i = 0; i < 20; ++i) begin
      #1;
      sum = a.add(sum, i);
    end
    `checkd(sum, 190);
    pkg_only::bump(1);
    `checkd(pkg_only::counter, 4);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
