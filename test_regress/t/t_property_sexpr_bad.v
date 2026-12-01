// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Antmicro
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  bit val;

  always @(posedge clk) begin
    $write("*-* All Finished *-*\n");
    $finish;
  end

  assert property (@(posedge clk) ##1 not val);
  assert property (@(posedge clk) (@(posedge clk) not val) ##1 val);
  // '##' binds tighter than 'throughout', so the left operand is a sequence
  assert property (@(posedge clk) ##2 !val throughout val);
  assert property (@(posedge clk) val[*2] throughout val);
  assert property (@(posedge clk) val[->2] throughout val);
  assert property (@(posedge clk) val[=2] throughout val);
  assert property (@(posedge clk) (val and val) throughout val);
endmodule
