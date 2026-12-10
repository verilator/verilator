// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  bit clk = 0;
  always #5 clk = ~clk;

  bit s, a, b, c, d, e;
  bit [5:0] failed;  // Assertions that failed since the last check

  // Throughout guard spanning a ranged repetition
  assert property (@(posedge clk) s |-> a throughout (b [*1:2] ##1 c))
  else failed[0] = 1;
  // Same, with a condition fused to the end of the repetition
  assert property (@(posedge clk) s |-> a throughout (b [*1:2] ##0 c ##1 d))
  else failed[1] = 1;
  // Nested throughout guards
  assert property (@(posedge clk) s |-> a throughout (e throughout (b [*1:2] ##0 c ##1 d)))
  else failed[2] = 1;
  // Two throughout guards in sequence, overlapping on one tick
  assert property (@(posedge clk) s |-> (a throughout (b ##0 c)) ##0 (e throughout (c ##1 d)))
  else failed[3] = 1;
  // Two throughout guards in sequence, on separate ticks
  assert property (@(posedge clk) s |-> (a throughout (b ##0 c)) ##1 (e throughout (d ##0 !c)))
  else failed[4] = 1;
  // Bounded always guard
  assert property (@(posedge clk) s |-> always [0:2] a)
  else failed[5] = 1;

  task automatic step(bit s_i, bit a_i, bit b_i, bit c_i, bit d_i, bit e_i);
    @(negedge clk) begin
      s = s_i;
      a = a_i;
      b = b_i;
      c = c_i;
      d = d_i;
      e = e_i;
    end
  endtask

  // Let the attempt finish over an idle cycle, then check which assertions failed
  task automatic check(bit [5:0] exp);
    step(0, 0, 0, 0, 0, 0);
    @(negedge clk) begin
      `checkh(failed, exp);
      failed = 0;
    end
  endtask

  initial begin
    // One repetition, then c
    step(1, 1, 1, 0, 0, 1);
    step(0, 1, 0, 1, 0, 1);
    check(6'b111110);
    // a dropped at c
    step(1, 1, 1, 0, 0, 1);
    step(0, 0, 0, 1, 0, 1);
    check(6'b111111);
    // a dropped after two repetitions
    step(1, 1, 1, 0, 0, 1);
    step(0, 1, 1, 0, 0, 1);
    step(0, 0, 0, 1, 0, 1);
    check(6'b111111);
    // Fused c, then d
    step(1, 1, 1, 1, 0, 1);
    step(0, 1, 0, 0, 1, 1);
    check(6'b100001);
    // a dropped at d, where the sequential guards no longer need it
    step(1, 1, 1, 1, 0, 1);
    step(0, 0, 0, 0, 1, 1);
    check(6'b100111);
    // e dropped at d
    step(1, 1, 1, 1, 0, 1);
    step(0, 1, 0, 0, 1, 0);
    check(6'b111101);
    // a dropped on the first tick
    step(1, 0, 1, 1, 0, 1);
    step(0, 1, 0, 0, 1, 1);
    check(6'b111111);
    // e dropped on the first tick, where the separate-tick guards do not need it yet
    step(1, 1, 1, 1, 0, 0);
    step(0, 1, 0, 0, 1, 1);
    check(6'b101101);
    // a held for three ticks
    step(1, 1, 0, 0, 0, 0);
    step(0, 1, 0, 0, 0, 0);
    step(0, 1, 0, 0, 0, 0);
    check(6'b011111);
    // a dropped on the third tick
    step(1, 1, 0, 0, 0, 0);
    step(0, 1, 0, 0, 0, 0);
    step(0, 0, 0, 0, 0, 0);
    check(6'b111111);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
