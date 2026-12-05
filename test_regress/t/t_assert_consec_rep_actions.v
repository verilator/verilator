// DESCRIPTION: Verilator: preserve concurrent SVA pass and fail actions
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Madhusudan Kannan
// SPDX-License-Identifier: CC0-1.0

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

  always #5 clk = ~clk;

  assert property (@(posedge clk) s |-> a[*1:$] ##0 b)
    pass_actions++;
  else fail_actions++;

  // Exercise the non-overlapped pass-action lowering path as well.
  assert property (@(posedge clk) s |=> b)
    nonoverlap_pass_actions++;
  else nonoverlap_fail_actions++;

  // Runtime pass-only implication: exercise the no-failure-action split path.
  assert property (@(posedge clk) pass_only_s |-> b)
    pass_only_actions++;

  // Keep the no-fail-action path on the same live-repetition lowering used by
  // the pass/fail regression above.
  assert property (@(posedge clk) live_pass_only_s |-> a[*1:$] ##0 b)
    pass_only_actions++;

  // Exercise ordinary implication pass/fail action splitting independently of repetition.
  assert property (@(posedge clk) simple_s |-> simple_a)
    simple_pass_actions++;
  else simple_fail_actions++;

  // A multi-cycle antecedent stays on the general pass-action path.
  assert property (@(posedge clk) (delayed_s ##1 delayed_mid) |-> delayed_b)
    delayed_pass_actions++;
  else delayed_fail_actions++;

  initial begin
    // At the first posedge the assertion starts with s=1, a=1, b=0.
    // At the next posedge the old attempt fails while s=0 gives a vacuous pass.
    @(negedge clk);
    s = 0;
    a = 0;
    @(negedge clk);
    if (pass_actions != 1 || fail_actions != 1)
      $fatal(1, "expected one pass and one failure, got %0d and %0d", pass_actions,
             fail_actions);
    if (nonoverlap_pass_actions != 1 || nonoverlap_fail_actions != 1)
      $fatal(1, "unexpected non-overlapped counts: %0d and %0d", nonoverlap_pass_actions,
             nonoverlap_fail_actions);
    if (pass_only_actions != 4)
      $fatal(1, "unexpected pass-only count: %0d", pass_only_actions);
    delayed_s = 1;
    @(negedge clk);
    delayed_s = 0;
    delayed_mid = 1;
    delayed_b = 1;
    @(negedge clk);
    delayed_mid = 0;
    delayed_b = 0;
    // Three attempts pass vacuously and the delayed antecedent passes once.
    if (delayed_pass_actions != 4 || delayed_fail_actions != 0)
      $fatal(1, "unexpected delayed implication counts: %0d and %0d", delayed_pass_actions,
             delayed_fail_actions);
    simple_s = 1;
    simple_a = 0;
    @(negedge clk);
    simple_s = 0;
    @(negedge clk);
    if (simple_fail_actions != 1)
      $fatal(1, "expected one ordinary implication failure, got %0d", simple_fail_actions);
    repeat (5) @(negedge clk);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule

module live_rep_cover_test (input logic clk);
  int cycle = 0;
  int hits = 0;

  always @(posedge clk) cycle <= cycle + 1;

  cover sequence (@(posedge clk)
    (cycle == 0) ##1 (1'b1[*1:$] ##0 1'b1)) hits++;

  initial begin
    repeat (6) @(posedge clk);
    @(negedge clk);
    if (hits != 5) $fatal(1, "expected five sequence matches, got %0d", hits);
  end
endmodule
