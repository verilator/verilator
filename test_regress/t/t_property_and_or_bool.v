// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Flavien Solt
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);

  int cyc = 0;
  logic p = 1'b0;
  logic q = 1'b0;
  logic c = 1'b0;

  int and_lor_f = 0;
  int and_lor_neg_f = 0;
  int and_bor_f = 0;
  int logand_lor_f = 0;
  int and_lor_hold_f = 0;

  // IEEE 1800-2023 16.12.6: a property 'and' fails when either operand fails,
  // also when an operand is a boolean disjunction. With p = q = c = 0 the first
  // four properties fail at every tick, the last one never does.
  assert property (@(posedge clk) p and (q || c))
  else and_lor_f++;

  assert property (@(posedge clk) !c and (q || c))
  else and_lor_neg_f++;

  assert property (@(posedge clk) p and (q | c))
  else and_bor_f++;

  assert property (@(posedge clk) !c && (q || c))
  else logand_lor_f++;

  assert property (@(posedge clk) !p and (!q || c))
  else and_lor_hold_f++;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 10) begin
      `checkd(and_bor_f > 5, 1);
      `checkd(and_lor_f, and_bor_f);
      `checkd(and_lor_neg_f, and_bor_f);
      `checkd(logand_lor_f, and_bor_f);
      `checkd(and_lor_hold_f, 0);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
