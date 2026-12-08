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
  assert property (@(posedge clk) (val or val) throughout val);
  assert property (@(posedge clk) (val intersect val) throughout val);
  assert property (@(posedge clk) (val within val) throughout val);
  assert property (@(posedge clk) (s_eventually val) throughout val);
  assert property (@(posedge clk) (val until val) throughout val);
  assert property (@(posedge clk) (accept_on (val) val) throughout val);
  assert property (@(posedge clk) (val |-> val) throughout val);
  assert property (@(posedge clk) (val |=> val) throughout (val ##1 val));
  assert property (@(posedge clk) (val #-# val) throughout val);
  assert property (@(posedge clk) (always [0:1] val) throughout (val ##1 val));
  assert property (@(posedge clk) (not val) throughout val);
  assert property (@(posedge clk) (@(posedge clk) val) throughout val);
  // A sequence instance is not an expression, even a boolean one or one used before
  sequence s_val;
    val ##1 val;
  endsequence
  assert property (@(posedge clk) s_val);
  assert property (@(posedge clk) s_val throughout val);
  sequence s_bool;
    val;
  endsequence
  assert property (@(posedge clk) s_bool throughout val);
endmodule
