// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// A DPI export called from a program thread runs in the Reactive region
// (IEEE 1800-2023 24.3.1), so after a clock edge it sees that edge's updates.

program pgm;
  import "DPI-C" context task dpi_import(output int o);

  initial begin
    int o;
    dpi_import(o);
    `checkd($time, 5);
    `checkd(o, 1);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endprogram

module t;
  bit clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;

  export "DPI-C" task export_wait;
  task automatic export_wait(output int o);
    @(posedge clk);
    o = cyc;
  endtask

  pgm u_pgm ();
endmodule
