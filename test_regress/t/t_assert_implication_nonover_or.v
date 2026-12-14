// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Marco Brambilla
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);

  int cyc = 0;
  logic a = 0, x = 0, y = 0, a2 = 0, x2 = 0, y2 = 0, a3 = 0, x3 = 0, y3 = 0;
  int fail_or = 0, fail_or_noparen = 0, fail_prop_or = 0, fail_multi_ante = 0;
  int fail_delay_or = 0, fail_and = 0;
  int cov_prop_or = 0, cov_prop_lor = 0, cov_seq_or = 0, cov_seq_lor = 0;
  int pass_top_or = 0, fail_top_or = 0, pass_top_not_or = 0, fail_top_not_or = 0;
  int fail_rep0 = 0, fail_rep1 = 0, fail_nonbool_l = 0, fail_nonbool_l2 = 0, fail_nonbool_r = 0;

  // a in cycles 3, 6, 9, 12; the consequent cycle after each has
  //   cycle 4: x=0 y=0 -> every disjunction fails
  //   cycle 7: x=1 y=0, cycle 10: x=0 y=1, cycle 13: x=1 y=1 -> no disjunction fails
  assert property (@(posedge clk) a |=> (x || y))
  else fail_or = fail_or + 1;
  assert property (@(posedge clk) a |=> x || y)
  else fail_or_noparen = fail_or_noparen + 1;
  assert property (@(posedge clk) a |=> (x or y))
  else fail_prop_or = fail_prop_or + 1;
  assert property (@(posedge clk) a ##1 1 |-> (x || y))
  else fail_multi_ante = fail_multi_ante + 1;
  assert property (@(posedge clk) a |-> ##1 (x || y))
  else fail_delay_or = fail_delay_or + 1;
  assert property (@(posedge clk) a |=> (x && y))
  else fail_and = fail_and + 1;

  // Disjunctions of three terms. b is high until cycle 20 and z is high only in cycle 19,
  // so they fail in cycle 4 too
  logic b = 1, z = 0, z2 = 0;
  int fail_or3 = 0, fail_or3_nest = 0, fail_prop_or3 = 0, fail_or3_impl = 0, fail_or3_impl2 = 0;
  int fail_or3_seq = 0, fail_or3_hold = 0;
  assert property (@(posedge clk) a |=> (x || y || z))
  else fail_or3 = fail_or3 + 1;
  assert property (@(posedge clk) a |=> (x || y) || z)
  else fail_or3_nest = fail_or3_nest + 1;
  assert property (@(posedge clk) a |=> (x or y or z))
  else fail_prop_or3 = fail_prop_or3 + 1;
  assert property (@(posedge clk) a |=> b |-> (x || y || z))
  else fail_or3_impl = fail_or3_impl + 1;
  assert property (@(posedge clk) a ##1 b |-> (x || y || z))
  else fail_or3_seq = fail_or3_seq + 1;
  // Checked in cycles 5, 8, 11, 14, where x, y and z are all low
  assert property (@(posedge clk) a |=> $stable(b) |=> (x || y || z))
  else fail_or3_impl2 = fail_or3_impl2 + 1;
  // a2 is true only in cycle 15 and z2 in cycle 16, so the last term holds
  assert property (@(posedge clk) a2 |=> (x3 || y3 || z2))
  else fail_or3_hold = fail_or3_hold + 1;

  // A top-level disjunction must reject too; 'not' of it fails where it holds
  assert property (@(posedge clk) x or y) pass_top_or = pass_top_or + 1;
  else fail_top_or = fail_top_or + 1;
  assert property (@(posedge clk) not (x or y)) pass_top_not_or = pass_top_not_or + 1;
  else fail_top_not_or = fail_top_not_or + 1;

  // Antecedents with a consecutive repetition. a2 is true only in cycle 15 and x2 in cycle 16,
  // so every real match holds; the empty matches of a2[*0:2] must not start the consequent
  assert property (@(posedge clk) a2 [* 0: 2] |=> (x2 or y2))
  else fail_rep0 = fail_rep0 + 1;
  // a is true in cycles 3, 6, 9, 12: a[*1:2] fails once, in cycle 4
  assert property (@(posedge clk) a [* 1: 2] |=> (x or y))
  else fail_rep1 = fail_rep1 + 1;

  // An operand that is not a plain boolean keeps the merge vertex. a3 is true in cycle 17
  // and y3 in cycle 18, so each holds and nothing may be reported.
  assert property (@(posedge clk) a3 |=> ((not (x3 |-> y3)) or y3))
  else fail_nonbool_l = fail_nonbool_l + 1;
  assert property (@(posedge clk) a3 |=> ((not (x3 |=> y3)) or y3))
  else fail_nonbool_l2 = fail_nonbool_l2 + 1;
  assert property (@(posedge clk) a3 |=> (y3 or(not (x3 |-> y3))))
  else fail_nonbool_r = fail_nonbool_r + 1;

  // Disjunctions as operands of 'and', abort and 'throughout'. q, c and p are bits 0, 1 and 2
  // of cyc one cycle late: q || c is false in cycles 0, 1, 5, 9, 13 and 17, p is true in
  // cycles 5-8 and 13-16
  logic p = 0, q = 0, c = 0;
  int fail_and_lor = 0, fail_and_or = 0;
  assert property (@(posedge clk) p and (q || c))
  else fail_and_lor = fail_and_lor + 1;
  assert property (@(posedge clk) p and (q or c))
  else fail_and_or = fail_and_or + 1;
  // r is true in cycles 6-9 and s in cycles 12-14. They change only where the result is the
  // same whether or not the abort condition is sampled. w is false in cycles 10 and 11
  logic r = 0, s = 0, w = 1;
  int fail_reject = 0, fail_accept = 0, fail_throughout = 0;
  assert property (@(posedge clk) reject_on (r) (q || c))
  else fail_reject = fail_reject + 1;
  assert property (@(posedge clk) accept_on (s) (q || c))
  else fail_accept = fail_accept + 1;
  assert property (@(posedge clk) w throughout (q || c))
  else fail_throughout = fail_throughout + 1;
  // As implication bodies, checked in cycles 5, 6, 9, 10 and 13
  logic g = 0;
  int fail_impl_and = 0, fail_impl_reject = 0, fail_impl_accept = 0, fail_impl_throughout = 0;
  assert property (@(posedge clk) g |=> p and (q || c))
  else fail_impl_and = fail_impl_and + 1;
  assert property (@(posedge clk) g |=> reject_on (r) (q || c))
  else fail_impl_reject = fail_impl_reject + 1;
  assert property (@(posedge clk) g |=> accept_on (s) (q || c))
  else fail_impl_accept = fail_impl_accept + 1;
  assert property (@(posedge clk) g |=> w throughout (q || c))
  else fail_impl_throughout = fail_impl_throughout + 1;

  // Disjunctions as an 'intersect' operand, a followed-by body and concatenation steps
  int fail_intersect = 0, fail_followed_by = 0, fail_seq_first = 0, fail_seq_mid = 0;
  assert property (@(posedge clk) (w throughout (q || c)) intersect p)
  else fail_intersect = fail_intersect + 1;
  assert property (@(posedge clk) g #-# (q || c))
  else fail_followed_by = fail_followed_by + 1;
  assert property (@(posedge clk) (q || c) ##1 w)
  else fail_seq_first = fail_seq_first + 1;
  assert property (@(posedge clk) g |-> w ##1 (q || c) ##1 w)
  else fail_seq_mid = fail_seq_mid + 1;

  // x or y is true in cycles 7, 10 and 13
  cover property (@(posedge clk) x or y) cov_prop_or = cov_prop_or + 1;
  cover property (@(posedge clk) x || y) cov_prop_lor = cov_prop_lor + 1;
  cover sequence (@(posedge clk) x or y) cov_seq_or = cov_seq_or + 1;
  cover sequence (@(posedge clk) x || y) cov_seq_lor = cov_seq_lor + 1;
  // Three-term top-level cover sequences: x or y in cycles 7, 10, 13 and z in cycle 19
  int cov_seq_or3 = 0, cov_seq_lor3 = 0;
  cover sequence (@(posedge clk) x or y or z) cov_seq_or3 = cov_seq_or3 + 1;
  cover sequence (@(posedge clk) x || y || z) cov_seq_lor3 = cov_seq_lor3 + 1;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    a <= (cyc == 2 || cyc == 5 || cyc == 8 || cyc == 11);
    x <= (cyc == 6 || cyc == 12);
    y <= (cyc == 9 || cyc == 12);
    a2 <= (cyc == 14);
    x2 <= (cyc == 15);
    z2 <= (cyc == 15);
    z <= (cyc == 18);
    b <= (cyc < 19);
    a3 <= (cyc == 16);
    y3 <= (cyc == 17);
    q <= cyc[0];
    c <= cyc[1];
    p <= cyc[2];
    r <= (cyc >= 5 && cyc <= 8);
    s <= (cyc >= 11 && cyc <= 13);
    w <= (cyc != 9 && cyc != 10);
    g <= (cyc == 3 || cyc == 4 || cyc == 7 || cyc == 8 || cyc == 11);
    if (cyc == 20) begin
      `checkd(fail_or, 1);
      `checkd(fail_or_noparen, 1);
      `checkd(fail_prop_or, 1);
      `checkd(fail_multi_ante, 1);
      `checkd(fail_delay_or, 1);
      `checkd(fail_and, 3);
      `checkd(fail_or3, 1);
      `checkd(fail_or3_nest, 1);
      `checkd(fail_prop_or3, 1);
      `checkd(fail_or3_impl, 1);
      `checkd(fail_or3_seq, 1);
      `checkd(fail_or3_impl2, 4);
      `checkd(fail_or3_hold, 0);
      `checkd(cov_prop_or, 3);
      `checkd(cov_prop_lor, 3);
      `checkd(cov_seq_or, 3);
      `checkd(cov_seq_lor, 3);
      `checkd(cov_seq_or3, 4);
      `checkd(cov_seq_lor3, 4);
      `checkd(pass_top_or, 3);
      `checkd(fail_top_or, 17);
      `checkd(pass_top_not_or, 17);
      `checkd(fail_top_not_or, 3);
      `checkd(fail_rep0, 0);
      `checkd(fail_rep1, 1);
      `checkd(fail_nonbool_l, 0);
      `checkd(fail_nonbool_l2, 0);
      `checkd(fail_nonbool_r, 0);
      `checkd(fail_and_lor, 14);
      `checkd(fail_and_or, 14);
      `checkd(fail_reject, 9);
      `checkd(fail_accept, 5);
      `checkd(fail_throughout, 8);
      `checkd(fail_impl_and, 4);
      `checkd(fail_impl_reject, 4);
      `checkd(fail_impl_accept, 2);
      `checkd(fail_impl_throughout, 4);
      `checkd(fail_intersect, 14);
      `checkd(fail_followed_by, 17);
      `checkd(fail_seq_first, 7);
      `checkd(fail_seq_mid, 4);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
