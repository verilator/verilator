// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Flavien Solt
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);

  int cyc = 0;
  int fails = 0;  // All failures, to catch a cycle reported twice

  // 'within' fails when the outer sequence fails or when all placements of the inner
  // sequence inside it have failed (IEEE 1800-2023 16.9.10). Cycle n is the posedge where
  // cyc is n. Attempts fail in distinct cycles. Therefore, bit n of a mask records a failure
  // in cycle n.

  // Booleans: 'a within b' is 'a && b'. a is false in cycles 3 and 8, b in cycle 5
  wire a = !(cyc == 3 || cyc == 8);
  wire b = (cyc != 5);
  bit [31:0] fail_bool = '0;
  assert property (@(posedge clk) a within b)
  else begin
    fail_bool[$sampled(cyc)] = 1'b1;
    fails = fails + 1;
  end

  // Boolean inside a two-cycle window, started in cycles 1, 5, 9 and 13. The attempt of cycle
  // 1 has no x in cycles 1-2, the one of cycle 5 no u in cycle 5, the one of cycle 9 no v in
  // cycle 10: failures in cycles 2, 5 and 10
  wire c = (cyc == 1 || cyc == 5 || cyc == 9 || cyc == 13);
  wire x = !(cyc == 1 || cyc == 2);
  wire u = (cyc != 5);
  wire v = (cyc != 10);
  bit [31:0] fail_slack = '0;
  assert property (@(posedge clk) c |-> (x within (u ##1 v)))
  else begin
    fail_slack[$sampled(cyc)] = 1'b1;
    fails = fails + 1;
  end

  // Two-cycle sequence inside a three-cycle window, started in cycles 3, 8, 14 and 17. In
  // the attempt of cycle 3 both placements fail in cycle 4 (no e in cycles 3-4), before the
  // window ends. In the one of cycle 8 both fail in cycle 10 (no f in cycles 9-10). The one of
  // cycle 14 holds with the second placement. In the one of cycle 17 the window fails in
  // cycle 19 (no k). Failures: cycles 4, 10 and 19
  wire g = (cyc == 3 || cyc == 8 || cyc == 14 || cyc == 17);
  wire e = !(cyc == 3 || cyc == 4 || cyc == 14);
  wire f = !(cyc == 9 || cyc == 10);
  wire h = 1'b1;
  wire k = (cyc != 19);
  bit [31:0] fail_seq = '0;
  assert property (@(posedge clk) g |-> ((e ##1 f) within (h ##2 k)))
  else begin
    fail_seq[$sampled(cyc)] = 1'b1;
    fails = fails + 1;
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 22) begin
      `checkh(fail_bool, (1 << 3) | (1 << 5) | (1 << 8));
      `checkh(fail_slack, (1 << 2) | (1 << 5) | (1 << 10));
      `checkh(fails, 9);
      `checkh(fail_seq, (1 << 4) | (1 << 10) | (1 << 19));
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
