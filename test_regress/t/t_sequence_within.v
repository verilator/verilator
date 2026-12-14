// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv, expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkd(gotv, expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// IEEE 1800-2023 16.9.10: seq1 within seq2

module t (
    input clk
);
  integer cyc = 0;
  reg [63:0] crc = '0;

  // Non-adjacent CRC bits (gap > max delay) to avoid LFSR correlation.
  wire a = crc[0];
  wire b = crc[7];
  wire c = crc[15];
  wire d = crc[23];

  int count_p1 = 0;
  int count_p2 = 0;
  int count_p3 = 0;
  int count_p4 = 0;
  int count_p5 = 0;
  int count_p6 = 0;
  int count_p7 = 0;
  int count_p8 = 0;
  int count_p9 = 0;
  int count_p10 = 0;
  int count_or = 0;

  // Boolean within boolean: equivalent to `a && b`.
  assert property (@(posedge clk) disable iff (cyc < 10) (a & b) |-> (a within b))
    count_p1 <= count_p1 + 1;

  // Boolean within constant true: always passes when a is high.
  assert property (@(posedge clk) disable iff (cyc < 10) a |-> (a within 1'b1))
    count_p2 <= count_p2 + 1;

  // `a` must hold at some offset within the c ##1 d window.
  cover property (@(posedge clk) disable iff (cyc < 10) a within (c ##1 d))
    count_p3 <= count_p3 + 1;

  // `a` within a length-3 outer (four possible offsets).
  cover property (@(posedge clk) disable iff (cyc < 10) a within (c ##3 d))
    count_p4 <= count_p4 + 1;

  // Equal-length inner/outer: single offset, reduces to intersect.
  assert property (@(posedge clk) disable iff (cyc < 10)
      (a & c) |-> ((a ##1 1'b1) within (c ##1 1'b1)))
    count_p5 <= count_p5 + 1;

  // Inner length 1, outer length 3 -> three offsets (0, 1, 2).
  cover property (@(posedge clk) disable iff (cyc < 10) (a ##1 b) within (c ##3 d))
    count_p6 <= count_p6 + 1;

  // Inner length 2, outer length 3 -> two offsets (0, 1).
  cover property (@(posedge clk) disable iff (cyc < 10) (a ##2 b) within (c ##3 d))
    count_p7 <= count_p7 + 1;

  // within nested inside intersect: both must match equal length.
  cover property (@(posedge clk) disable iff (cyc < 10)
      ((a ##1 b) within (c ##2 d)) intersect (a ##2 b))
    count_p8 <= count_p8 + 1;

  // within combined with throughout on the outer: throughout's rhs
  // fixedLength still feeds into within.
  cover property (@(posedge clk) disable iff (cyc < 10) a within (a throughout (b ##1 c)))
    count_p9 <= count_p9 + 1;

  // within on the RHS of intersect: forces the parser into the direct
  // `sexpr yWITHIN sexpr` grammar rule (IEEE 1800-2023 17.7.1) rather
  // than the pexpr-copied variant used at property top level.
  cover property (@(posedge clk) disable iff (cyc < 10)
      (a ##3 b) intersect ((c ##1 d) within (a ##3 b)))
    count_p10 <= count_p10 + 1;

  // Sequence 'or' as outer operand is not flattened and over-counts.
  cover property (@(posedge clk) disable iff (cyc < 10) a within ((b ##1 c) or (c ##1 d)))
    count_or <= count_or + 1;

  // 'within' fails when the outer sequence fails or when all placements of the inner
  // sequence inside it have failed. Cycle n is the posedge where cyc is n. Attempts of one
  // assertion fail in distinct cycles: bit n of its mask records the failure of cycle n.
  int fails = 0;  // All failures, to catch cycles reported twice

  // Booleans: 'ba within bb' is 'ba && bb'. ba is false in cycles 3 and 8, bb in cycle 5
  wire ba = !(cyc == 3 || cyc == 8);
  wire bb = (cyc != 5);
  bit [31:0] fail_bool = '0;
  assert property (@(posedge clk) ba within bb)
  else begin
    fail_bool[$sampled(cyc)] = 1'b1;
    fails = fails + 1;
  end

  // Boolean inside two-cycle windows, started in cycles 1, 5, 9 and 13. The attempt of cycle
  // 1 has no sx in cycles 1-2, the one of cycle 5 no su in cycle 5, the one of cycle 9 no sv
  // in cycle 10: failures in cycles 2, 5 and 10
  wire ss = (cyc == 1 || cyc == 5 || cyc == 9 || cyc == 13);
  wire sx = !(cyc == 1 || cyc == 2);
  wire su = (cyc != 5);
  wire sv = (cyc != 10);
  bit [31:0] fail_slack = '0;
  assert property (@(posedge clk) ss |-> (sx within (su ##1 sv)))
  else begin
    fail_slack[$sampled(cyc)] = 1'b1;
    fails = fails + 1;
  end

  // Two-cycle sequence inside three-cycle windows, started in cycles 3, 8, 14 and 17. In
  // the attempt of cycle 3 both placements fail in cycle 4 (no qe in cycles 3-4), before the
  // window ends. In the one of cycle 8 both fail in cycle 10 (no qf in cycles 9-10). The one
  // of cycle 14 holds with the second placement. In the one of cycle 17 the window fails in
  // cycle 19 (no qk). Failures: cycles 4, 10 and 19
  wire qs = (cyc == 3 || cyc == 8 || cyc == 14 || cyc == 17);
  wire qe = !(cyc == 3 || cyc == 4 || cyc == 14);
  wire qf = !(cyc == 9 || cyc == 10);
  wire qk = (cyc != 19);
  bit [31:0] fail_seq = '0;
  assert property (@(posedge clk) qs |-> ((qe ##1 qf) within (1'b1 ##2 qk)))
  else begin
    fail_seq[$sampled(cyc)] = 1'b1;
    fails = fails + 1;
  end

  // 'within' as inner sequence of 'within', started in cycles 3, 8, 14 and 20. In the attempt
  // of cycle 3 the first placement has no nu in cycle 3 and the second no nx in cycles 4-5.
  // In the one of cycle 8 the window fails in cycle 10 (no nq). The one of cycle 14 holds
  // with the second placement. In the one of cycle 20 the placements have no nu in cycles
  // 20 and 21. Failures: cycles 5, 10 and 21
  wire ns = (cyc == 3 || cyc == 8 || cyc == 14 || cyc == 20);
  wire nx = !(cyc == 4 || cyc == 5);
  wire nu = !(cyc == 3 || cyc == 14 || cyc == 20 || cyc == 21);
  wire nq = (cyc != 10);
  bit [31:0] fail_nested = '0;
  assert property (@(posedge clk) ns |-> ((nx within (nu ##1 1'b1)) within (1'b1 ##2 nq)))
  else begin
    fail_nested[$sampled(cyc)] = 1'b1;
    fails = fails + 1;
  end

  // 'within' inside one operand of 'intersect', started in cycles 3, 8, 14 and 20. The attempt
  // of cycle 3 has no ia in cycles 3-4, the one of cycle 8 no ic in cycle 8, the one of
  // cycle 20 no ig in cycle 22. The one of cycle 14 holds. Failures: cycles 4, 8 and 22
  wire is = (cyc == 3 || cyc == 8 || cyc == 14 || cyc == 20);
  wire ia = !(cyc == 3 || cyc == 4);
  wire ic = (cyc != 8);
  wire ig = (cyc != 22);
  bit [31:0] fail_intersect = '0;
  assert property (@(posedge clk)
      is |-> (((ia within (ic ##1 1'b1)) ##1 1'b1) intersect (1'b1 ##2 ig)))
  else begin
    fail_intersect[$sampled(cyc)] = 1'b1;
    fails = fails + 1;
  end

  initial $assertvacuousoff;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};

    if (cyc == 0) begin
      crc <= 64'h5aef0c8d_d70a4497;
    end
    else if (cyc == 99) begin
      `checkh(crc, 64'hc77bb9b3784ea091);
      // p1/p2/p5 use |->; the NFA currently fires the pass action on
      // vacuous passes too, so counts are inflated vs. others. Pre-existing
      // engine-wide behavior, not within-specific.
      `checkd(count_p1, 23);  // Other sims: 23, or 16
      `checkd(count_p2, 44);  // Other sims: 44, or 21
      `checkd(count_p3, 19);  // Other sims: 20
      `checkd(count_p4, 22);
      `checkd(count_p5, 26);
      `checkd(count_p6, 16);
      `checkd(count_p7, 9);
      `checkd(count_p8, 4);
      `checkd(count_p9, 10);
      `checkd(count_p10, 15);
      `checkd(count_or, 39);  // IEEE 1800-2023 16.9.10 gives 33
      `checkh(fail_bool, (1 << 3) | (1 << 5) | (1 << 8));
      `checkh(fail_slack, (1 << 2) | (1 << 5) | (1 << 10));
      `checkh(fail_seq, (1 << 4) | (1 << 10) | (1 << 19));
      `checkh(fail_nested, (1 << 5) | (1 << 10) | (1 << 21));
      `checkh(fail_intersect, (1 << 4) | (1 << 8) | (1 << 22));
      `checkd(fails, 15);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
