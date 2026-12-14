// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Reporter;
  virtual task report(ref int count);
    count++;
  endtask
endclass

module t (
    input clk
);
  int cyc;
  bit b = 1;
  int n_virtual;
  Reporter reporter = new;

  // Each attempt failing on the same tick calls the virtual task once.
  assert property (@(posedge clk) b [* 2])
  else reporter.report(n_virtual);

  always @(posedge clk) begin
    cyc <= cyc + 1;
    // Two attempts fail at the first tick sampling b low, and one at the second.
    b <= !(cyc == 2 || cyc == 3);
    if (cyc == 8) begin
      `checkd(n_virtual, 3);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
