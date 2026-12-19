// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

// Per-attempt assertion outcome counts.

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;

  bit clk;
  always #5 clk = ~clk;

  int cyc = 0;

  initial $assertpasson;

  // Overlapping attempts maturing in the same time slot
  bit imp_a = 1, imp_b = 0;
  bit chain_a = 1, chain_b = 0, chain_c = 0;
  bit range_a = 1, range_b = 0;
  int imp_pass = 0, imp_fail = 0;
  int chain_pass = 0, chain_fail = 0;
  int range_pass = 0, range_fail = 0, range_cover = 0;

  assert property (@(posedge clk) imp_a |-> ##1 imp_b) imp_pass++;
  else imp_fail++;

  assert property (@(posedge clk) chain_a ##1 chain_b ##1 chain_c) chain_pass++;
  else chain_fail++;

  assert property (@(posedge clk) range_a ##[1:2] range_b) range_pass++;
  else range_fail++;
  cover property (@(posedge clk) range_a ##[1:2] range_b) range_cover++;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 0) begin
      imp_a <= 0;
      chain_a <= 1;
      chain_b <= 1;
      range_a <= 1;
      range_b <= 0;
    end
    else if (cyc == 1) begin
      imp_a <= 0;
      imp_b <= 0;
      chain_a <= 0;
      chain_b <= 0;
      chain_c <= 1;
      range_a <= 0;
      range_b <= 1;
    end
  end

  // The same multiplicity through the large-range ring-buffer path
  bit large_a = 0, large_b = 0;
  int large_pass = 0, large_fail = 0, large_cover = 0, large_imp_at_b = 0;

  assert property (@(posedge clk) large_a ##[1:300] large_b) large_pass++;
  else large_fail++;
  cover property (@(posedge clk) large_a ##[1:300] large_b) large_cover++;
  assert property (@(posedge clk) large_a |-> ##[1:300] large_b) if (large_b) large_imp_at_b++;

  initial begin
    @(negedge clk) large_a = 1;
    @(negedge clk) large_a = 1;
    @(negedge clk) begin
      large_a = 0;
      large_b = 1;
    end
    @(negedge clk) large_b = 0;
  end

  // Negation swaps each attempt's verdict at the tagged cycle
  bit neg_a = 0, neg_b = 0;
  bit neg_chain_a = 0, neg_chain_b = 0, neg_chain_c = 0, neg_chain_target = 0;
  bit neg_imp_a = 0, neg_imp_b = 0, neg_imp_c = 0, neg_imp_target = 0;
  int neg_fail_at_b = 0, neg_large_fail_at_b = 0;
  int neg_chain_pass = 0, neg_chain_fail = 0, neg_chain_cover = 0;
  int neg_imp_pass = 0;
  int vacuous_pass = 0, negated_vacuous_pass = 0;

  assert property (@(posedge clk) not (neg_a ##[1:2] neg_b))
  else if (neg_b) neg_fail_at_b++;
  assert property (@(posedge clk) not (neg_a ##[1:300] neg_b))
  else if (neg_b) neg_large_fail_at_b++;

  assert property (@(posedge clk) not (neg_chain_a ##1 neg_chain_b ##1 neg_chain_c)) begin
    if (neg_chain_target) neg_chain_pass++;
  end
  else begin
    if (neg_chain_target) neg_chain_fail++;
  end
  cover property (@(posedge clk) not (neg_chain_a ##1 neg_chain_b ##1 neg_chain_c))
    if (neg_chain_target) neg_chain_cover++;

  // One nonvacuous and one vacuous pass in the same clock
  assert property (@(posedge clk) neg_imp_a |-> not (neg_imp_b ##1 neg_imp_c))
    if (neg_imp_target) neg_imp_pass++;

  assert property (@(posedge clk) 0 |-> ##1 1) vacuous_pass++;
  assert property (@(posedge clk) 0 |-> not (##1 1)) negated_vacuous_pass++;

  initial begin
    @(negedge clk) begin
      neg_a = 1;
      neg_chain_a = 1;
      neg_imp_a = 1;
      neg_imp_b = 1;
    end
    @(negedge clk) begin
      neg_a = 1;
      neg_chain_a = 1;
      neg_chain_b = 1;
      neg_imp_a = 0;
      neg_imp_b = 0;
      neg_imp_target = 1;
    end
    @(negedge clk) begin
      neg_a = 0;
      neg_b = 1;
      neg_chain_a = 0;
      neg_chain_b = 0;
      neg_chain_c = 1;
      neg_chain_target = 1;
      neg_imp_target = 0;
    end
    @(negedge clk) begin
      neg_b = 0;
      neg_chain_target = 0;
    end
  end

  // A followed-by antecedent miss fails even when the consequent is negated, unlike
  // one inside the negation, which succeeds vacuously, so a cover does not count it
  wire fb_b = cyc % 4 == 0;
  wire fb_c = cyc % 2 == 0;
  wire fb_d = cyc % 4 == 1;
  wire fb_e = cyc % 3 == 0;
  wire fb_f = cyc % 4 < 2;
  int fb_miss_fail = 0, fb_cover = 0, fb_both_pass = 0, fb_both_fail = 0, fb_rep_fail = 0;
  int fb_not_cover = 0, fb_not_fail = 0, fb_neg_pass = 0, fb_and_cover = 0;

  assert property (@(posedge clk) fb_c #-# not (fb_e #-# fb_b))
  else fb_miss_fail++;
  cover property (@(posedge clk) fb_c #-# not (fb_e #-# fb_b)) fb_cover++;
  cover property (@(posedge clk) not (fb_c #-# fb_b)) fb_not_cover++;
  assert property (@(posedge clk) not (fb_c #-# fb_b))
  else fb_not_fail++;
  assert property (@(posedge clk) fb_c #-# not fb_b) fb_neg_pass++;
  // A miss of an operand of `and` is not vacuous
  cover property (@(posedge clk) not ((fb_c #-# fb_b) and (fb_b ##1 fb_d))) fb_and_cover++;
  // A match of one attempt and an antecedent miss of the next fail on the same tick
  assert property (@(posedge clk) fb_c #-# not (fb_b ##1 fb_d)) fb_both_pass++;
  else fb_both_fail++;
  assert property (@(posedge clk) fb_c #-# not (fb_f[*2]))
  else fb_rep_fail++;

  // Property-case branches of different lengths failing on the same tick
  logic [1:0] selector;
  int case_fail = 0;

  always_comb begin
    if (cyc == 2) selector = 0;
    else if (cyc == 3) selector = 1;
    else selector = 2;
  end

  assert property (@(posedge clk) case (selector) 0: 1'b1 ##2 1'b0; 1: 1'b1 ##1 1'b0; default: 1'b1;
  endcase)
  else case_fail++;

  // Alternative sequence matches belong to one assertion evaluation.
  bit guard = 1;
  int throughout_or_fail = 0;

  sequence twice; (1'b1 ##0 1'b1) or(1'b1 ##0 1'b1); endsequence

  assert property (@(posedge clk) guard throughout (twice ##2 1'b1))
  else throughout_or_fail++;

  initial begin
    repeat (4) @(negedge clk);
    guard = 0;
    @(negedge clk) guard = 1;
  end

  // A property whose body is a property instance (IEEE 1800-2023 16.12) also runs the fail
  // statement for every attempt that fails (IEEE 1800-2023 16.14.1)
  wire inst_a = cyc == 2;
  wire inst_b = cyc == 2 || cyc == 4;
  int inst_or_fail = 0, inst_goto_fail = 0;

  property p_or(x, y, z);
    x |=> y || z;
  endproperty
  property p_or_chain(x, y, z);
    p_or(x, y, z);
  endproperty
  property p_goto(x, y);
    x [->2] |-> y;
  endproperty
  property p_goto_chain(x, y);
    p_goto(x, y);
  endproperty

  assert property (@(posedge clk) p_or_chain(inst_a, 1'b0, 1'b0))
  else inst_or_fail++;
  assert property (@(posedge clk) p_goto_chain(inst_b, 1'b0))
  else inst_goto_fail++;

  // Single-cycle property operands of 'and' fail once per failing attempt
  wire sc_a = cyc % 3 != 0;
  wire sc_b = cyc % 4 < 2;
  int sc_and_fail = 0, sc_and_range_fail = 0;

  assert property (@(posedge clk) sc_a and not (sc_b[*1]))
  else sc_and_fail++;
  assert property (@(posedge clk) sc_a and not (sc_b[*1:1]))
  else sc_and_range_fail++;

  // Procedural assertions take the clock of their always block
  wire rep_a = cyc % 5 == 0;
  wire rep_b = cyc % 3 == 2;
  wire rep_c = cyc % 4 == 1;
  int proc_range_pass = 0, proc_range_fail = 0, proc_rep2_fail = 0, proc_rep2_width_fail = 0;
  int proc_rep_fail = 0, proc_goto_pass = 0, proc_goto_fail = 0;
  int proc_goto_next_pass = 0, proc_goto_next_fail = 0;

  always @(posedge clk) assert property (sc_a |-> sc_b[*1:1]) proc_range_pass++;
  else proc_range_fail++;
  always @(posedge clk) assert property (not (sc_b[*2:2])) else proc_rep2_fail++;
  always @(posedge clk) assert property (sc_a |-> sc_b[*2:2'd2]) else proc_rep2_width_fail++;
  always @(posedge clk) assert property (rep_a |-> rep_b[->2]) else proc_rep_fail++;
  always @(posedge clk) assert property (rep_a |-> rep_b[->1]) else proc_rep_fail++;
  always @(posedge clk) assert property (rep_a |-> rep_b[=2]) else proc_rep_fail++;
  always @(posedge clk) assert property (rep_b[->2] |-> rep_c) proc_goto_pass++;
  else proc_goto_fail++;
  always @(posedge clk) assert property (rep_b[->2] |=> rep_c) proc_goto_next_pass++;
  else proc_goto_next_fail++;

  // A property instance chain under default clocking
  default_chain u_default_chain (
      .clk(clk),
      .b(inst_b)
  );

  always @(negedge clk) begin
    if (cyc == 12) begin
      `checkd(imp_pass, 10);
      `checkd(imp_fail, 1);
      `checkd(chain_pass, 2);
      `checkd(chain_fail, 11);
      `checkd(range_pass, 1);
      `checkd(range_fail, 10);
      `checkd(range_cover, 1);
      `checkd(large_pass, 1);
      `checkd(large_fail, 10);
      `checkd(large_cover, 1);
      `checkd(large_imp_at_b, 2);
      `checkd(neg_fail_at_b, 1);
      `checkd(neg_large_fail_at_b, 1);
      `checkd(neg_chain_pass, 2);
      `checkd(neg_chain_fail, 2);
      `checkd(neg_chain_cover, 1);
      `checkd(neg_imp_pass, 2);
      `checkd(fb_miss_fail, 7);
      `checkd(fb_cover, 1);
      `checkd(fb_not_cover, 3);
      `checkd(fb_not_fail, 3);
      `checkd(fb_neg_pass, 3);
      `checkd(fb_and_cover, 9);
      `checkd(fb_both_pass, 3);
      `checkd(fb_both_fail, 9);
      `checkd(fb_rep_fail, 9);
      `checkd(vacuous_pass, 12);
      `checkd(negated_vacuous_pass, 12);
      `checkd(case_fail, 2);
      `checkd(throughout_or_fail, 3);
      `checkd(inst_or_fail, 1);
      `checkd(inst_goto_fail, 3);
      `checkd(sc_and_fail, 8);
      `checkd(sc_and_range_fail, 8);
      `checkd(proc_range_pass, 8);
      `checkd(proc_range_fail, 4);
      `checkd(proc_rep2_fail, 3);
      `checkd(proc_rep2_width_fail, 6);
      `checkd(proc_rep_fail, 0);
      `checkd(proc_goto_pass, 3);
      `checkd(proc_goto_fail, 6);
      `checkd(proc_goto_next_pass, 3);
      `checkd(proc_goto_next_fail, 3);
      `checkd(u_default_chain.fail, 3);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule

module default_chain (
    input clk,
    input b
);
  default clocking @(posedge clk);
  endclocking

  property p_goto(x, y);
    x [->2] |-> y;
  endproperty
  property p_goto_chain(x, y);
    p_goto(x, y);
  endproperty

  int fail = 0;

  assert property (p_goto_chain(b, 1'b0))
  else fail++;
endmodule
