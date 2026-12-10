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

  // 'and' fails when either operand fails from the attempt's start, also when attempts
  // overlap (IEEE 1800-2023 16.9.5). Cycle n is the posedge where cyc is n; failures are
  // counted through cycle 20.
  // q and c are bits 1 and 2 of cyc one cycle late: q is true in cycles 3-4, 7-8, 11-12,
  // 15-16 and 19-20, q | c is false in cycles 0-2, 9-10 and 17-18. d ##1 e fails from cycles
  // 3, 12 and 15. No two attempts fail in the same cycle
  logic q = 0, c = 0, d = 1, e = 1;
  int fail_q = 0, fail_bor = 0, fail_lor = 0;
  assert property (@(posedge clk) (d ##1 e) and q)
  else fail_q = fail_q + 1;
  assert property (@(posedge clk) (d ##1 e) and (q | c))
  else fail_bor = fail_bor + 1;
  assert property (@(posedge clk) (d ##1 e) and (q || c))
  else fail_lor = fail_lor + 1;

  // Operands of different lengths: a ##1 b fails from cycles 2, 6 and 11, u ##2 v from
  // cycles 5, 11 and 14
  logic a = 1, b = 1, u = 1, v = 1;
  int fail_seq = 0;
  assert property (@(posedge clk) (a ##1 b) and (u ##2 v))
  else fail_seq = fail_seq + 1;

  // Isolated attempts as implication bodies: g starts them in cycles 4, 6, 9, 12 and 15,
  // g2 in cycles 2, 6, 10 and 14
  logic g = 0, g2 = 0;
  int fail_impl_q = 0, fail_impl_bor = 0, fail_impl_lor = 0, fail_impl_seq = 0;
  assert property (@(posedge clk) g |=> (d ##1 e) and q)
  else fail_impl_q = fail_impl_q + 1;
  assert property (@(posedge clk) g |=> (d ##1 e) and (q | c))
  else fail_impl_bor = fail_impl_bor + 1;
  assert property (@(posedge clk) g |=> (d ##1 e) and (q || c))
  else fail_impl_lor = fail_impl_lor + 1;
  assert property (@(posedge clk) g2 |=> (a ##1 b) and (u ##2 v))
  else fail_impl_seq = fail_impl_seq + 1;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    q <= cyc[1];
    c <= cyc[2];
    d <= (cyc != 11);
    e <= (cyc != 3 && cyc != 15);
    a <= (cyc != 1 && cyc != 10);
    b <= (cyc != 6);
    u <= (cyc != 4);
    v <= (cyc != 12 && cyc != 15);
    g <= (cyc == 2 || cyc == 4 || cyc == 7 || cyc == 10 || cyc == 13);
    g2 <= (cyc == 0 || cyc == 4 || cyc == 8 || cyc == 12);
    if (cyc == 21) begin
      `checkd(fail_q, 14);
      `checkd(fail_bor, 10);
      `checkd(fail_lor, 10);
      `checkd(fail_seq, 5);
      `checkd(fail_impl_q, 4);
      `checkd(fail_impl_bor, 3);
      `checkd(fail_impl_lor, 3);
      `checkd(fail_impl_seq, 3);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
