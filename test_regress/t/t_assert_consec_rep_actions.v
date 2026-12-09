// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Madhusudan Kannan
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// Clock edges: posedge at 5, 15, 25, ...; negedge at 10, 20, 30, ...
// Vacuous successes run the pass action (IEEE 1800-2023 16.14.7, no $assertvacuousoff).
module t;
  logic clk = 0;
  logic s = 1;
  logic a = 1;
  logic b = 0;
  int pass_actions = 0;
  int fail_actions = 0;
  int nonoverlap_pass_actions = 0;
  int nonoverlap_fail_actions = 0;
  int pass_only_actions = 0;
  int simple_pass_actions = 0;
  int simple_fail_actions = 0;
  int delayed_pass_actions = 0;
  int delayed_fail_actions = 0;
  logic pass_only_s = 0;
  logic live_pass_only_s = 0;
  logic simple_s = 0;
  logic simple_a = 1;
  logic delayed_s = 0;
  logic delayed_mid = 0;
  logic delayed_b = 0;

  live_rep_cover_test liveRepCoverTest (clk);
  live_replay_action_test liveReplayActionTest (clk);
  sequence_or_trigger_test sequenceOrTriggerTest (clk);
  logical_or_trigger_test logicalOrTriggerTest (clk);
  sequence_or_consequent_test sequenceOrConsequentTest (clk);
  simultaneous_fail_replay_test simultaneousFailReplayTest (clk);
  followed_by_live_rep_test followedByLiveRepTest (clk);
  pass_action_vacuity_test passActionVacuityTest (clk);
  sampled_disable_test sampledDisableTest (clk);
  failure_action_disable_test failureActionDisableTest (clk);
  fail_off_pass_action_test failOffPassActionTest (clk);

  always #5 clk = ~clk;

  assert property (@(posedge clk) s |-> a[*1:$] ##0 b)
    pass_actions++;
  else fail_actions++;

  // A true antecedent requires the consequent at the following sampling event.
  assert property (@(posedge clk) s |=> b)
    nonoverlap_pass_actions++;
  else nonoverlap_fail_actions++;

  // A false antecedent takes the vacuous pass action when no failure action is present.
  assert property (@(posedge clk) pass_only_s |-> b)
    pass_only_actions++;

  // A false antecedent also takes the vacuous pass action for an unbounded consequent.
  assert property (@(posedge clk) live_pass_only_s |-> a[*1:$] ##0 b)
    pass_only_actions++;

  // An ordinary implication fails when its antecedent is true and its consequent is false.
  assert property (@(posedge clk) simple_s |-> simple_a)
    simple_pass_actions++;
  else simple_fail_actions++;

  // A multi-cycle antecedent is followed by a matching consequent on a later tick.
  assert property (@(posedge clk) (delayed_s ##1 delayed_mid) |-> delayed_b)
    delayed_pass_actions++;
  else delayed_fail_actions++;

  initial begin
    // At t=5 the assertion starts with s=1, a=1, b=0.
    // At t=15 that attempt fails while s=0 gives a vacuous pass.
    @(negedge clk);
    s = 0;
    a = 0;
    @(negedge clk);
    `checkh(pass_actions, 1);
    `checkh(fail_actions, 1);
    // Both pass-only assertions pass vacuously at t=5 and t=15.
    `checkh(pass_only_actions, 4);
    delayed_s = 1;
    @(negedge clk);
    delayed_s = 0;
    delayed_mid = 1;
    delayed_b = 1;
    @(negedge clk);
    delayed_mid = 0;
    delayed_b = 0;
    // Attempts at t=5, 15 and 35 pass vacuously; the attempt at t=25 passes at t=35.
    `checkh(delayed_pass_actions, 4);
    `checkh(delayed_fail_actions, 0);
    simple_s = 1;
    simple_a = 0;
    @(negedge clk);
    simple_s = 0;
    @(negedge clk);
    // Attempts at t=5..35 pass vacuously, t=45 fails, t=55 passes vacuously.
    `checkh(simple_pass_actions, 5);
    `checkh(simple_fail_actions, 1);
    repeat (5) @(negedge clk);
    $write("*-* All Finished *-*\n");
    $finish;
  end

  // The true antecedent at t=5 requires b at t=15, so this attempt fails.
  initial begin
    repeat (3) @(negedge clk);
    `checkh(nonoverlap_fail_actions, 1);
  end
endmodule

// An alternative sequence antecedent may match through either sequence operand.
module sequence_or_trigger_test (
    input logic clk
);
  logic first = 1;
  logic second = 0;
  logic a = 1;
  logic b = 1;
  int passes = 0;
  int failures = 0;

  sequence first_seq;
    first;
  endsequence
  sequence second_seq;
    second;
  endsequence

  assert property (@(posedge clk) (first_seq or second_seq) |-> a[*1:$] ##0 b)
    passes++;
  else failures++;

  initial begin
    @(negedge clk);
    first = 0;
    a = 0;
    @(negedge clk);
    // t=5 matches once through first_seq; t=15 passes vacuously.
    `checkh(passes, 2);
    `checkh(failures, 0);
  end
endmodule

// A logical-OR antecedent succeeds when either boolean operand is true.
module logical_or_trigger_test (
    input logic clk
);
  logic first = 1;
  logic second = 0;
  logic a = 1;
  logic b = 1;
  int passes = 0;
  int failures = 0;

  assert property (@(posedge clk) (first || second) |-> a[*1:$] ##0 b)
    passes++;
  else failures++;

  initial begin
    @(negedge clk);
    first = 0;
    a = 0;
    @(negedge clk);
    // t=5 matches once through first; t=15 passes vacuously.
    `checkh(passes, 2);
    `checkh(failures, 0);
  end
endmodule

// A sequence disjunction in the consequent succeeds when either sequence matches.
module sequence_or_consequent_test (
    input logic clk
);
  logic s = 1;
  logic a = 1;
  logic b = 1;
  logic c = 0;
  int passes = 0;
  int failures = 0;

  assert property (@(posedge clk) s |-> ((a[*1:$] ##0 b) or c))
    passes++;
  else failures++;

  initial begin
    @(negedge clk);
    s = 0;
    a = 0;
    @(negedge clk);
    // t=5 matches once through the repetition; t=15 passes vacuously.
    `checkh(passes, 2);
    `checkh(failures, 0);
  end
endmodule

// A pending failure and a vacuous pass on the same sample both run their actions.
module live_replay_action_test (
    input logic clk
);
  logic s = 1;
  logic a = 1;
  logic b = 0;
  int pass_actions = 0;
  int fail_actions = 0;
  int pass_only_actions = 0;

  assert property (@(posedge clk) s |-> a[*1:$] ##0 b) pass_actions++;
  else fail_actions++;

  assert property (@(posedge clk) s |-> a[*1:$] ##0 b) pass_only_actions++;

  initial begin
    @(negedge clk);
    s = 0;
    a = 0;
    @(negedge clk);
    // The t=5 attempt fails at t=15, where a new attempt passes vacuously.
    `checkh(pass_actions, 1);
    `checkh(fail_actions, 1);
    `checkh(pass_only_actions, 1);
  end
endmodule

// At t=15 a pending attempt fails while a new attempt passes vacuously; t=25 and t=35 also pass.
module pass_action_vacuity_test (
    input logic clk
);
  logic s = 1;
  logic a = 1;
  logic b = 0;
  int passes = 0;

  assert property (@(posedge clk) s |-> a[*1:$] ##0 b) passes++;

  initial begin
    #7;
    s = 0;
    a = 0;
    #30;
    `checkh(passes, 3);
  end
endmodule

// A sampled disable at t=25 discards the two attempts pending since t=5 and t=15.
module sampled_disable_test (
    input logic clk
);
  logic s = 1;
  logic a = 1;
  logic b = 0;
  logic d = 0;
  int fails = 0;

  assert property (@(posedge clk) disable iff ($sampled(d)) s |-> a[*3:$] ##0 b)
  else fails++;

  initial begin
    #17;
    s = 0;
    a = 0;
    d = 1;
    #10;
    d = 0;
    a = 1;
    #20;
    `checkh(fails, 0);
  end
endmodule

// s #-# p fails when s does not match (IEEE 1800-2023 16.12.9), so at t=15 the pending
// consequent of the t=5 attempt and the new attempt both fail.
module followed_by_live_rep_test (
    input logic clk
);
  logic s = 1;
  logic a = 1;
  logic b = 0;
  int passes = 0;
  int failures = 0;

  assert property (@(posedge clk) s #-# a[*1:$] ##0 b) passes++;
  else failures++;

  initial begin
    @(negedge clk);
    s = 0;
    a = 0;
    @(negedge clk);
    `checkh(passes, 0);
    `checkh(failures, 2);
  end
endmodule

// Each failed attempt runs the action block once (IEEE 1800-2023 16.12).
// Two pending consequents fail together at t=65 while a new attempt passes vacuously.
module simultaneous_fail_replay_test (
    input logic clk
);
  logic s = 0;
  logic a = 0;
  logic b = 0;
  int pass_with_fail = 0;
  int fail_with_pass = 0;
  int fail_only = 0;

  assert property (@(posedge clk) s |-> a[*1:$] ##0 b)
    pass_with_fail++;
  else fail_with_pass++;

  assert property (@(posedge clk) s |-> a[*1:$] ##0 b)
  else fail_only++;

  initial begin
    // Attempts at t=5..35 pass vacuously; t=45 and t=55 start pending attempts.
    repeat (4) @(negedge clk);
    s = 1;
    a = 1;
    @(negedge clk);
    @(negedge clk);
    s = 0;
    a = 0;
    @(negedge clk);
    `checkh(pass_with_fail, 5);
    `checkh(fail_with_pass, 2);
    `checkh(fail_only, 2);
  end
endmodule

// Both attempts finish in the Observed region before either failure action runs in the
// Reactive region (IEEE 1800-2023 16.12), so disabling the assertion in the first action
// does not cancel the second failure.
module failure_action_disable_test (
    input logic clk
);
  logic s = 1;
  logic a = 1;
  logic dis = 0;
  int failures = 0;

  assert property (@(posedge clk) disable iff (dis) s |-> a[*1:$] ##0 1'b0)
  else begin
    failures++;
    dis = 1;
  end

  initial begin
    repeat (2) @(negedge clk);
    s = 0;
    a = 0;
    @(negedge clk);
    `checkh(failures, 2);
  end
endmodule

// A cover sequence reports every match of each attempt (IEEE 1800-2023 16.14.3).
module live_rep_cover_test (
    input logic clk
);
  int cycle = 0;
  int hits = 0;

  always @(posedge clk) cycle <= cycle + 1;

  cover sequence (@(posedge clk)
    (cycle == 0) ##1 (1'b1[*1:$] ##0 1'b1)) hits++;

  initial begin
    repeat (6) @(posedge clk);
    @(negedge clk);
    `checkh(hits, 5);
  end
endmodule

// $assertfailoff suppresses only failure actions (IEEE 1800-2023 20.11). It applies to every
// assertion, so it is issued at t=70, after all other checks in this file.
module fail_off_pass_action_test (
    input logic clk
);
  logic s = 0;
  logic a = 0;
  logic b = 0;
  int passes = 0;
  int failures = 0;

  assert property (@(posedge clk) s |-> a[*1:$] ##0 b) passes++;
  else failures++;

  initial begin
    // Attempts at t=5..65 pass vacuously.
    repeat (7) @(negedge clk);
    $assertfailoff;
    s = 1;
    a = 1;
    @(negedge clk);
    s = 0;
    a = 0;
    @(negedge clk);
    // At t=85 the attempt pending since t=75 fails silently while a new attempt passes
    // vacuously; that pass action still runs.
    `checkh(passes, 8);
    `checkh(failures, 0);
  end
endmodule
