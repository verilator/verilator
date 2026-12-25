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

  // A boolean operand next to a sequence that is not of fixed length. k is false in cycles 3
  // and 12, m in cycles 6 and 15, n in cycles 8, 9 and 17, h in cycle 19
  logic k = 1, m = 1, n = 1, h = 1;
  int fail_rep = 0, fail_goto = 0, fail_unb = 0, fail_range = 0;
  assert property (@(posedge clk) (m [*2]) and k)
  else fail_rep = fail_rep + 1;
  assert property (@(posedge clk) k and (n [-> 1]))
  else fail_goto = fail_goto + 1;
  assert property (@(posedge clk) (m ##[1:$] n) and k)
  else fail_unb = fail_unb + 1;
  assert property (@(posedge clk) (m ##[1:2] n) and k)
  else fail_range = fail_range + 1;
  // Isolated attempts as implication bodies, started in cycles 3, 7, 12, 15 and 18
  logic g3 = 0;
  int fail_impl_rep = 0, fail_impl_rep_range = 0, fail_impl_goto = 0;
  int fail_impl_throughout = 0, fail_impl_unb = 0, fail_impl_range = 0;
  assert property (@(posedge clk) g3 |=> (m [*2]) and k)
  else fail_impl_rep = fail_impl_rep + 1;
  assert property (@(posedge clk) g3 |=> (n [*2:3]) and k)
  else fail_impl_rep_range = fail_impl_rep_range + 1;
  assert property (@(posedge clk) g3 |=> k and (n [-> 1]))
  else fail_impl_goto = fail_impl_goto + 1;
  assert property (@(posedge clk) g3 |=> (h throughout (m ##1 n)) and k)
  else fail_impl_throughout = fail_impl_throughout + 1;
  assert property (@(posedge clk) g3 |=> (m ##[1:$] n) and k)
  else fail_impl_unb = fail_impl_unb + 1;
  assert property (@(posedge clk) g3 |=> k and (m ##[1:2] n))
  else fail_impl_range = fail_impl_range + 1;

  // Chained 'and': every operand starts together
  int fail_chain_bools = 0, fail_chain_seqs = 0, fail_chain_seqs2 = 0, fail_chain_rep = 0;
  int fail_impl_chain_bools = 0, fail_impl_chain_seqs = 0, fail_impl_chain_seqs2 = 0;
  int fail_impl_chain_rep = 0;
  assert property (@(posedge clk) (d ##1 e) and k and h)
  else fail_chain_bools = fail_chain_bools + 1;
  assert property (@(posedge clk) k and (d ##1 e) and (a ##1 b))
  else fail_chain_seqs = fail_chain_seqs + 1;
  assert property (@(posedge clk) (d ##1 e) and (a ##1 b) and k)
  else fail_chain_seqs2 = fail_chain_seqs2 + 1;
  assert property (@(posedge clk) (m [*2]) and k and h)
  else fail_chain_rep = fail_chain_rep + 1;
  assert property (@(posedge clk) g3 |=> (d ##1 e) and k and h)
  else fail_impl_chain_bools = fail_impl_chain_bools + 1;
  assert property (@(posedge clk) g3 |=> k and (d ##1 e) and (a ##1 b))
  else fail_impl_chain_seqs = fail_impl_chain_seqs + 1;
  assert property (@(posedge clk) g3 |=> (d ##1 e) and (a ##1 b) and k)
  else fail_impl_chain_seqs2 = fail_impl_chain_seqs2 + 1;
  assert property (@(posedge clk) g3 |=> (m [*2]) and k and h)
  else fail_impl_chain_rep = fail_impl_chain_rep + 1;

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
    k <= (cyc != 2 && cyc != 11);
    m <= (cyc != 5 && cyc != 14);
    n <= (cyc != 7 && cyc != 8 && cyc != 16);
    h <= (cyc != 18);
    g3 <= (cyc == 1 || cyc == 5 || cyc == 10 || cyc == 13 || cyc == 16);
    if (cyc == 21) begin
      `checkd(fail_q, 14);
      `checkd(fail_bor, 10);
      `checkd(fail_lor, 10);
      `checkd(fail_seq, 5);
      `checkd(fail_impl_q, 4);
      `checkd(fail_impl_bor, 3);
      `checkd(fail_impl_lor, 3);
      `checkd(fail_impl_seq, 3);
      `checkd(fail_rep, 6);
      `checkd(fail_goto, 2);
      `checkd(fail_unb, 4);
      `checkd(fail_impl_rep, 3);
      `checkd(fail_impl_rep_range, 3);
      `checkd(fail_impl_goto, 2);
      `checkd(fail_impl_throughout, 5);
      `checkd(fail_impl_unb, 3);
      `checkd(fail_range, 5);
      `checkd(fail_impl_range, 4);
      `checkd(fail_chain_bools, 4);
      `checkd(fail_chain_seqs, 6);
      `checkd(fail_chain_seqs2, 6);
      `checkd(fail_chain_rep, 7);
      `checkd(fail_impl_chain_bools, 3);
      `checkd(fail_impl_chain_seqs, 3);
      `checkd(fail_impl_chain_seqs2, 3);
      `checkd(fail_impl_chain_rep, 3);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
