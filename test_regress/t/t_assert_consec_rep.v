// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  logic clk = 0;
  always #5 clk = ~clk;

  localparam int MIN_N = 3;

  int cyc;
  reg [63:0] crc;

  // Derive signals from non-adjacent CRC bits
  wire a = crc[0];
  wire b = crc[4];
  wire c = crc[8];
  wire d = crc[12];

  int count_fail1 = 0;
  int count_fail2 = 0;
  int count_fail3 = 0;
  int count_fail4 = 0;
  int count_fail5 = 0;
  int count_fail6 = 0;
  int count_fail7 = 0;
  int count_fail8 = 0;
  int count_fail9 = 0;
  int count_fail10 = 0;
  int count_fail11 = 0;
  int count_fail12 = 0;
  int count_fail13 = 0;
  int count_fail14 = 0;
  int count_fail15 = 0;
  int count_fail16 = 0;
  int count_fail17 = 0;
  int count_fail18 = 0;
  int count_fail19 = 0;
  int count_fail20 = 0;
  int count_fail21 = 0;
  int count_fail22 = 0;
  int count_fail23 = 0;
  int count_fail24 = 0;
  unbounded_rep_reject_test unboundedRepRejectTest (clk);
  reject_shape_runtime_test rejectShapeRuntimeTest (clk);
  reject_shape_composite_test rejectShapeCompositeTest (clk);
  sampled_disable_gate_test sampledDisableGateTest (clk);

  // Test: a[*3] |-> b
  assert property (@(posedge clk) a [* 3] |-> b)
  else count_fail1 <= count_fail1 + 1;

  // Test: a[*1] |-> c
  assert property (@(posedge clk) a [* 1] |-> c)
  else count_fail2 <= count_fail2 + 1;

  // Test: a[*2] |=> d
  assert property (@(posedge clk) a [* 2] |=> d)
  else count_fail3 <= count_fail3 + 1;

  // Test: b[*2] standalone
  assert property (@(posedge clk) b [* 2])
  else count_fail4 <= count_fail4 + 1;

  // Test: a[*10000] large count
  assert property (@(posedge clk) a [* 100] |-> b)
  else count_fail5 <= count_fail5 + 1;

  // Test: a[*1:3] ##1 b -- bounded range in SExpr
  assert property (@(posedge clk) a [* 1:3] ##1 b)
  else count_fail6 <= count_fail6 + 1;

  // Test: a[+] ##1 b -- one-or-more in SExpr
  assert property (@(posedge clk) a [+] ##1 b)
  else count_fail7 <= count_fail7 + 1;

  // Test: a[+] |-> b -- standalone [+]
  assert property (@(posedge clk) a [+] |-> b)
  else count_fail8 <= count_fail8 + 1;

  // Test: a[*] |-> b -- standalone [*]
  assert property (@(posedge clk) a [*] |-> b)
  else count_fail9 <= count_fail9 + 1;

  // Test: a[*1] ##1 b -- trivial [*1] in SExpr (restored to plain SExpr)
  assert property (@(posedge clk) a [* 1] ##1 b)
  else count_fail10 <= count_fail10 + 1;

  // Test: a[*] ##1 b -- zero-or-more in SExpr (minN==0 path)
  assert property (@(posedge clk) a [*] ##1 b)
  else count_fail11 <= count_fail11 + 1;

  // Parenthesized sampled-value functions followed by consecutive repetition
  assert property (@(posedge clk) ($stable(1'b0)) [+]);
  assert property (@(posedge clk) ($stable(a)) [+] |-> 1'b1);
  assert property (@(posedge clk) ($stable(a, clk)) [+] |-> 1'b1);
  assert property (@(posedge clk) ($fell(a)) [+] |-> 1'b1);
  assert property (@(posedge clk) ($past(a)) [+] |-> 1'b1);
  assert property (@(posedge clk) ($rose(a)) [+] |-> 1'b1);
  assert property (@(posedge clk) ($changed(a)) [+] |-> 1'b1);

  // Tests 12-13: explicit unbounded aliases
  assert property (@(posedge clk) a [*0:$] ##1 b)
  else count_fail12 <= count_fail12 + 1;
  assert property (@(posedge clk) a [*1:$] ##1 b)
  else count_fail13 <= count_fail13 + 1;

  // Tests 14-17: IEEE 1800-2023 F.3.4.2.1 expansion of arbitrary minima
  assert property (@(posedge clk) a [*2:$] ##1 b)
  else count_fail14 <= count_fail14 + 1;
  assert property (@(posedge clk) a ##1 a [+] ##1 b)
  else count_fail15 <= count_fail15 + 1;
  assert property (@(posedge clk) a [*MIN_N:$] ##1 b)
  else count_fail16 <= count_fail16 + 1;
  assert property (@(posedge clk) a [*2] ##1 a [+] ##1 b)
  else count_fail17 <= count_fail17 + 1;

  // Tests 18-21: unbounded repetition in antecedent and consequent positions
  assert property (@(posedge clk) a [*2:$] |-> b)
  else count_fail18 <= count_fail18 + 1;
  assert property (@(posedge clk) (a ##1 a [+]) |-> b)
  else count_fail19 <= count_fail19 + 1;
  assert property (@(posedge clk) c |-> a [*2:$])
  else count_fail20 <= count_fail20 + 1;
  assert property (@(posedge clk) c |-> (a ##1 a [+]))
  else count_fail21 <= count_fail21 + 1;

  // Test: Fail the middle required check of an exact repetition.
  assert property (@(posedge clk) cyc == 1 |-> ##1 (cyc != 3) [*3])
  else count_fail22 <= count_fail22 + 1;

  // Test: A bounded range succeeds at its minimum, later repetitions are optional.
  assert property (@(posedge clk) cyc == 1 |-> ##1 (cyc != 5) [*3:5])
  else count_fail23 <= count_fail23 + 1;

  // Test: The empty endpoint of [*0:1] must not remain live for a later match.
  assert property (@(posedge clk) cyc == 1 |-> (cyc == 2) [*0:1] ##1 (cyc == 2))
  else count_fail24 <= count_fail24 + 1;

  // Counter FSM with M>0: range > kChainLimit (256) forces counter vertex
  // creation; min>0 exercises the Gte/active gating path in resolveLinks and
  // emitNbaLogic. Cover-only so count_fail values above are undisturbed.
  cover property (@(posedge clk) ##[10:300] b);

  always @(posedge clk) begin
`ifdef TEST_VERBOSE
    $write("[%0t] cyc==%0d crc=%x a=%b b=%b c=%b d=%b\n", $time, cyc, crc, a, b, c, d);
`endif
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    if (cyc == 0) begin
      crc <= 64'h5aef0c8d_d70a4497;
    end
    else if (cyc == 99) begin
      `checkh(crc, 64'hc77bb9b3784ea091);
      `checkd(count_fail1, 5);
      `checkd(count_fail2, 25);  // One other sim: 19
      `checkd(count_fail3, 9);
      `checkd(count_fail4, 49);
      `checkd(count_fail5, 0);
      // NFA merge-node range [*M:N] over-counts rejects; match
      // detection is correct, only reject counting is imprecise
      `checkd(count_fail6, 59);  // All other sims: 51
      `checkd(count_fail7, 51);
      `checkd(count_fail8, 20);
      // IEEE 1800-2023 16.9.2 permits empty match of [*0]; NFA reports
      // rejects on each tick while others suppress
      `checkd(count_fail9, 49);  // Most others: 20, one other 49
      `checkd(count_fail10, 59);
      // a[*] ##1 b: NFA treats unbounded [*] as liveness (no reject);
      // Should be definite antecedent
      `checkd(count_fail11, 0);  // All other sims: 29
      `checkd(count_fail12, count_fail11);
      `checkd(count_fail13, count_fail7);
      `checkd(count_fail14, count_fail15);
      `checkd(count_fail16, count_fail17);
      `checkd(count_fail18, count_fail19);
      `checkd(count_fail20, count_fail21);
      `checkd(count_fail22, 1);
      `checkd(count_fail23, 0);
      `checkd(count_fail24, 1);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule

module reject_shape_runtime_test (input logic clk);
  logic min2_start = 0;
  logic min2_a = 1;
  logic min2_b = 0;
  logic prefix_start = 0;
  logic prefix_x = 1;
  logic prefix_a = 1;
  logic prefix_b = 0;
  logic nonoverlapped_start = 0;
  logic nonoverlapped_a = 0;
  logic nonoverlapped_b = 0;
  logic mid_start = 0;
  logic mid_a = 0;
  logic mid_b = 0;
  logic overlap_start = 0;
  logic overlap_a = 0;
  logic overlap_b = 0;
  int min2_failures = 0;
  int prefix_failures = 0;
  int nonoverlapped_failures = 0;
  int mid_failures = 0;
  int overlap_failures = 0;

  assert property (@(posedge clk)
    min2_start |-> min2_a[*2:$] ##0 min2_b)
  else min2_failures++;

  assert property (@(posedge clk)
    prefix_start |-> prefix_x ##2 (prefix_a[*1:$] ##0 prefix_b))
  else prefix_failures++;

  assert property (@(posedge clk)
    nonoverlapped_start |=> nonoverlapped_a[*1:$] ##0 nonoverlapped_b)
  else nonoverlapped_failures++;

  assert property (@(posedge clk)
    mid_start |-> mid_a[*1:$] ##0 mid_b)
  else mid_failures++;

  assert property (@(posedge clk)
    overlap_start |-> overlap_a[*1:$] ##0 overlap_b)
  else begin
    overlap_failures++;
  end

  initial begin
    repeat (2) @(negedge clk);
    min2_start = 1;
    @(negedge clk);
    min2_start = 0;
    repeat (2) @(negedge clk);
    min2_a = 0;

    prefix_start = 1;
    prefix_x = 1;
    prefix_a = 1;
    @(negedge clk);
    prefix_start = 0;
    repeat (3) @(negedge clk);
    prefix_a = 0;

    nonoverlapped_start = 1;
    nonoverlapped_a = 1;
    @(negedge clk);
    nonoverlapped_start = 0;
    @(negedge clk);
    nonoverlapped_a = 0;

    // Two overlapping attempts fail together when a drops; two later attempts match together.
    mid_start = 1;
    mid_a = 1;
    @(negedge clk);
    mid_start = 1;
    @(negedge clk);
    mid_start = 0;
    mid_a = 0;
    @(negedge clk);
    mid_start = 1;
    mid_a = 1;
    @(negedge clk);
    mid_start = 1;
    @(negedge clk);
    mid_start = 0;
    mid_b = 1;
    @(negedge clk);
    mid_a = 0;
    mid_b = 0;
    repeat (2) @(posedge clk);

    `checkh(min2_failures, 1);
    `checkh(prefix_failures, 1);
    `checkh(nonoverlapped_failures, 1);
    `checkh(mid_failures, 2);
  end

  initial begin
    repeat (2) @(negedge clk);
    overlap_start = 1;
    overlap_a = 1;
    @(negedge clk);
    overlap_start = 0;
    overlap_a = 0;
    @(negedge clk);
    `checkh(overlap_failures, 1);
  end
endmodule

// Nested implications and implies retain their assertion behavior when a repeated sequence
// appears as an operand.
module reject_shape_composite_test (input logic clk);
  logic start = 0;
  logic a = 0;
  logic b = 0;
  logic c = 0;
  int nested_true_failures = 0;
  int nested_consequent_failures = 0;
  int implies_failures = 0;
  int general_failures = 0;

  assert property (@(posedge clk) start |-> a)
  else general_failures++;

  assert property (@(posedge clk) start |-> ((a[*1:$] ##0 b) |-> 1'b1))
  else nested_true_failures++;

  assert property (@(posedge clk) start |-> ((a[*1:$] ##0 b) |-> c))
  else nested_consequent_failures++;

  // A false first operand makes the implication vacuously true.
  assert property (@(posedge clk) start |-> (c implies (a[*1:$] ##0 b)))
  else implies_failures++;

  initial begin
    repeat (2) @(negedge clk);
    a = 0;
    start = 1;
    @(negedge clk);
    start = 0;
    repeat (2) @(negedge clk);
    `checkh(general_failures, 1);

    // A pending attempt must not fail when the unbounded repetition drops.
    start = 1;
    a = 1;
    b = 0;
    c = 0;
    @(negedge clk);
    start = 0;
    a = 0;
    repeat (2) @(negedge clk);

    // A completed sequence must still fail its nested consequent.
    start = 1;
    a = 1;
    b = 1;
    c = 0;
    @(negedge clk);
    start = 0;
    a = 0;
    b = 0;
    repeat (2) @(negedge clk);

    // A completed sequence with c high must remain a passing composite case.
    start = 1;
    c = 1;
    a = 1;
    b = 1;
    @(negedge clk);
    start = 0;
    a = 0;
    b = 0;
    repeat (2) @(posedge clk);
    `checkh(nested_true_failures, 0);
    `checkh(nested_consequent_failures, 1);
    `checkh(implies_failures, 0);

  end
endmodule

// Directed checks for failed unbounded repetitions and a later ranged-delay candidate.
module unbounded_rep_reject_test (input logic clk);
  logic psel = 0;
  logic paddr = 0;
  logic pready = 0;
  logic psel_no_endpoint = 0;
  logic paddr_no_endpoint = 0;
  logic pready_no_endpoint = 0;
  logic range_start = 0;
  logic range_x = 0;
  logic range_a = 0;
  logic range_b = 0;
  logic disable_reset = 0;
  logic disable_start = 0;
  logic disable_a = 1;
  logic disable_b = 0;
  logic direct_disable_reset = 0;
  logic direct_disable_a = 1;
  logic direct_disable_b = 1;
  logic replay_a = 1;
  int failures = 0;
  int no_endpoint_failures = 0;
  int range_passes = 0;
  int range_failures = 0;
  int disable_failures = 0;
  int direct_disable_failures = 0;
  int replay_failures = 0;
  time replay_failure_times [0:3];
  int cycle = 0;
  int start_cycle = 0;
  int failure_cycle = 0;
  int no_endpoint_failure_cycle = 0;

  always @(posedge clk) cycle <= cycle + 1;

  assert property (@(posedge clk)
    $rose(psel) |->
    ($rose(psel) ##1 ((!$changed(paddr))[*1:$] ##0 (pready == 1))))
  else begin
    failures++;
    failure_cycle = $sampled(cycle);
  end

  assert property (@(posedge clk)
    $rose(psel_no_endpoint) |->
    ($rose(psel_no_endpoint) ##1 ((!$changed(paddr_no_endpoint))[*1:$]
                                  ##0 (pready_no_endpoint == 1))))
  else begin
    no_endpoint_failures++;
    no_endpoint_failure_cycle = $sampled(cycle);
  end

  assert property (@(posedge clk)
    range_start |-> ##[0:2] (range_x ##0 range_a[*1:$] ##0 range_b))
  range_passes++;
  else range_failures++;

  assert property (@(posedge clk) disable iff (disable_reset)
    disable_start |-> disable_a[*1:$] ##0 disable_b)
  else disable_failures++;

  assert property (@(posedge clk) disable iff (direct_disable_reset)
    direct_disable_a[*1:$] ##0 direct_disable_b)
  else direct_disable_failures++;

  assert property (@(posedge clk) replay_a[*1:$] ##0 1'b0)
  else begin
    if (replay_failures < 4) replay_failure_times[replay_failures] = $time;
    replay_failures++;
  end

  initial begin
    repeat (2) @(negedge clk);
    range_start = 1;
    range_x = 1;
    range_a = 1;
    @(negedge clk);
    range_start = 0;
    range_x = 0;
    range_a = 0;
    @(negedge clk);
    range_x = 1;
    range_a = 1;
    range_b = 1;
    @(negedge clk);
    `checkh(range_passes, 1);
    `checkh(range_failures, 0);
  end

  initial begin
    // Suppress vacuous pass actions for the count-based checks below.
    $assertvacuousoff(0);
  end

  initial begin
    repeat (2) @(negedge clk);
    psel = 1;
    psel_no_endpoint = 1;
    start_cycle = cycle;
    @(negedge clk);
    paddr = 1;
    paddr_no_endpoint = 1;
    pready = 1;
    repeat (3) @(posedge clk);
    `checkh(failures, 1);
    `checkh(failure_cycle, start_cycle + 1);
    `checkh(no_endpoint_failures, 1);
    `checkh(no_endpoint_failure_cycle, start_cycle + 1);
  end

  initial begin
    repeat (2) @(negedge clk);
    disable_start = 1;
    @(negedge clk);
    disable_start = 0;
    disable_reset = 1;
    disable_a = 0;
    @(negedge clk);
    disable_reset = 0;
    repeat (2) @(posedge clk);
    `checkh(disable_failures, 0);
  end

  initial begin
    repeat (2) @(negedge clk);
    direct_disable_reset = 1;
    direct_disable_a = 0;
    @(negedge clk);
    direct_disable_reset = 0;
    direct_disable_a = 1;
    repeat (2) @(posedge clk);
    `checkh(direct_disable_failures, 0);
  end

  initial begin
    repeat (2) @(posedge clk);
    @(negedge clk);
    replay_a = 0;
    repeat (2) @(posedge clk);
    @(negedge clk);
    `checkh(replay_failures, 4);
    `checkh(replay_failure_times[0] == replay_failure_times[1], 1);
    `checkh(replay_failure_times[1] == replay_failure_times[2], 1);
    `checkh(replay_failure_times[3] > replay_failure_times[2], 1);
  end
endmodule

module sampled_disable_gate_test (input logic clk);
  logic dis = 0;
  logic a = 1;
  int plainFailures = 0;
  int sampledFailures = 0;

  // Compare current-value and sampled-value disable conditions on identical attempts.
  assert property (@(posedge clk) disable iff (dis) a[*1:$] ##0 1'b0)
  else plainFailures++;

  // $sampled intentionally makes the disable operand use its sampled value, making the
  // per-cycle count gate observable: the two earlier attempts must not replay while disabled.
  assert property (@(posedge clk) disable iff ($sampled(dis)) a[*1:$] ##0 1'b0)
  else sampledFailures++;

  initial begin
    @(negedge clk);
    @(negedge clk);
    dis = 1;
    a = 0;
    @(negedge clk);
    dis = 0;
    @(negedge clk);
    `checkh(plainFailures, 1);
    `checkh(sampledFailures, 1);
  end
endmodule
