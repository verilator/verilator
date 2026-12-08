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

module t (
    input clk
);

  int cyc = 0;

  // PassOff (7) for concurrent (1) assumes (4) only
  initial begin
    $assertpasson;
    $assertcontrol(7, 1, 4);
  end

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
  bit neg_fin_a = 0, neg_fin_b = 0, neg_fin_c = 0;
  int neg_fail_at_b = 0, neg_large_fail_at_b = 0;
  int neg_chain_pass = 0, neg_chain_fail = 0, neg_chain_cover = 0;
  int neg_imp_pass = 0;
  int neg_fin_pass = 0, neg_fin_fail = 0;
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
  // At the target, one attempt dies at its final step and another at its first
  assert property (@(posedge clk) not (neg_fin_a ##1 neg_fin_b ##1 neg_fin_c)) begin
    if (neg_chain_target) neg_fin_pass++;
  end
  else neg_fin_fail++;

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
      neg_fin_a = 1;
    end
    @(negedge clk) begin
      neg_a = 1;
      neg_chain_a = 1;
      neg_chain_b = 1;
      neg_fin_a = 0;
      neg_fin_b = 1;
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
      neg_fin_b = 0;
      neg_imp_target = 0;
    end
    @(negedge clk) begin
      neg_b = 0;
      neg_chain_target = 0;
    end
  end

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

  // A later step of one attempt and the first step of the next failing on the same tick
  wire same_a = cyc % 3 == 0;
  wire same_b = cyc % 2 == 1;
  wire same_c = cyc % 4 != 0;
  wire same_d = cyc % 7 == 0;
  bit same_dis = 0;
  int same_pass = 0, same_fail = 0, same_dis_fail = 0, same_thr_fail = 0, same_range_fail = 0;

  always @(negedge clk) same_dis <= cyc == 4;

  assert property (@(posedge clk) same_a ##1 same_b) same_pass++;
  else same_fail++;
  assert property (@(posedge clk) disable iff (same_dis) same_a ##1 same_b)
  else same_dis_fail++;
  assert property (@(posedge clk) same_a ##1 (same_c throughout same_b))
  else same_thr_fail++;
  assert property (@(posedge clk) same_a ##[1:2] same_d)
  else same_range_fail++;
  int same_pass_only = 0;
  assert property (@(posedge clk) same_a ##1 same_b) same_pass_only++;
  bit same_c0 = 0;
  int same_thr_pass_only = 0;
  assert property (@(posedge clk) 1 ##1 (same_c0 throughout 1'b1)) same_thr_pass_only++;
  wire same_passoff_a = cyc % 2 == 0;
  int same_passoff = 0;
  assume property (@(posedge clk) same_passoff_a ##1 1'b1) same_passoff++;
  // An attempt that fails in several ways on one tick has one verdict
  bit same_one = 1, same_zero = 0;
  wire same_rep_a = cyc % 6 >= 3;
  wire same_rep_b = cyc % 6 == 1 || cyc % 6 == 2;
  int same_neg_and_pass = 0, same_rep_range_fail = 0;
  assert property (@(posedge clk) not ((same_one ##1 same_zero) and (same_one ##2 same_zero)))
    same_neg_and_pass++;
  assert property (@(posedge clk) same_rep_a [*2:3] ##[1:2] same_rep_b)
  else same_rep_range_fail++;
  // A negated consequent's match is a failure, and a followed-by antecedent miss stays one
  wire same_x = cyc % 2 == 0;
  wire same_na = cyc % 3 != 0;
  int same_negk_pass = 0, same_negk_pf_pass = 0, same_negk_pf_fail = 0;
  int same_negk_fby_pass = 0, same_negk_fby_fail = 0;
  int same_negv_pass = 0, same_negv_pf_pass = 0, same_negv_pf_fail = 0;
  int same_negv_fby_pass = 0, same_negv_fby_fail = 0;
  assert property (@(posedge clk) same_one |-> not (same_one [*2])) same_negk_pass++;
  assert property (@(posedge clk) same_one |-> not (same_one [*2])) same_negk_pf_pass++;
  else same_negk_pf_fail++;
  assert property (@(posedge clk) same_one #-# not (same_one [*2])) same_negk_fby_pass++;
  else same_negk_fby_fail++;
  // A goto repetition can match on its first tick
  int same_negk_goto_fail = 0;
  assert property (@(posedge clk) same_one |-> not (same_one [->1]))
  else same_negk_goto_fail++;
  assert property (@(posedge clk) same_x |-> not (same_na [*2])) same_negv_pass++;
  assert property (@(posedge clk) same_x |-> not (same_na [*2])) same_negv_pf_pass++;
  else same_negv_pf_fail++;
  assert property (@(posedge clk) same_x #-# not (same_na [*2])) same_negv_fby_pass++;
  else same_negv_fby_fail++;
  int same_negv_fby_cover = 0;
  cover property (@(posedge clk) same_x #-# not (same_na [*2])) same_negv_fby_cover++;
  // Under `not`, a followed-by antecedent miss is a pass
  int same_nfby_pass = 0, same_nfby_fail = 0, same_nfbyd_pass = 0, same_nfbyd_fail = 0;
  assert property (@(posedge clk) not (same_x #-# same_one ##1 same_one)) same_nfby_pass++;
  else same_nfby_fail++;
  assert property (@(posedge clk) not (same_x #=# same_one)) same_nfbyd_pass++;
  else same_nfbyd_fail++;
  // Passes of a negated sequence's attempts on a tick where another attempt fails
  wire same_g = cyc % 7 != 3;
  wire same_nb = cyc % 4 < 2;
  wire same_nc = cyc % 5 != 1;
  int same_neg_thr_pass = 0;
  assert property (@(posedge clk) not (same_g throughout (same_na ##1 same_nb ##1 same_nc)))
    same_neg_thr_pass++;
  // Two attempts of a negation passing on one tick, one after an unbounded repetition
  int same_negu_pass = 0, same_negu_fail = 0;
  assert property (@(posedge clk) not (same_b ##1 same_a [*1:$])) same_negu_pass++;
  else same_negu_fail++;
  // A boolean 'or' and a fixed-length 'and' each reject once per attempt
  int same_or_fail = 0, same_nor_pass = 0, same_nor_fail = 0;
  int same_and_pass = 0, same_and_fail = 0, same_nand_pass = 0, same_nand_fail = 0;
  assert property (@(posedge clk) same_a ##1 (same_b or same_zero) ##1 same_c)
  else same_or_fail++;
  assert property (@(posedge clk) not (same_a ##1 (same_b or same_zero) ##1 same_c))
    same_nor_pass++;
  else same_nor_fail++;
  assert property (@(posedge clk) (same_a ##1 same_b) and (same_a ##2 same_c)) same_and_pass++;
  else same_and_fail++;
  assert property (@(posedge clk) not ((same_a ##1 same_b) and (same_a ##2 same_c)))
    same_nand_pass++;
  else same_nand_fail++;
  // A negated 'and' with a variable-length operand fails on no attempt
  int same_nande_fail = 0;
  assert property (@(posedge clk) not ((same_b ##1 same_one [*0:1]) and same_zero))
  else same_nande_fail++;
  // An 'and' operand of 'or' still rejects
  int same_andor_pass = 0, same_andor_fail = 0;
  assert property (@(posedge clk)
      ((same_one ##1 same_b) and (same_one ##1 same_one)) or (same_one ##1 same_zero))
    same_andor_pass++;
  else same_andor_fail++;
  // A nested 'and' rejects on each operand's first step
  int same_and3_pass = 0, same_and3_fail = 0, same_nand3_pass = 0, same_nand3_fail = 0;
  assert property (@(posedge clk)
      (same_a ##1 same_b) and (same_one ##1 same_c) and (same_a ##2 same_c))
    same_and3_pass++;
  else same_and3_fail++;
  assert property (@(posedge clk)
      not ((same_a ##1 same_b) and (same_one ##1 same_c) and (same_a ##2 same_c)))
    same_nand3_pass++;
  else same_nand3_fail++;
  // A negated sequence 'or' without a pass action fails on its matches
  int same_nseqor_fail = 0;
  assert property (@(posedge clk) not ((same_a ##1 same_b) or (same_na ##2 same_x)))
  else same_nseqor_fail++;
  // A boolean 'or' operand of a fixed-length 'and' is one check per attempt
  int same_orand_pass = 0, same_orand_fail = 0, same_norand_pass = 0, same_norand_fail = 0;
  assert property (@(posedge clk) (same_x or same_a) and (same_na ##1 same_b)) same_orand_pass++;
  else same_orand_fail++;
  assert property (@(posedge clk) not ((same_x or same_a) and (same_na ##1 same_b)))
    same_norand_pass++;
  else same_norand_fail++;
  // Several threads per attempt: a later match of an attempt that already passed is not a pass.
  // Runs from cyc 14 with vacuous passes off.
  bit tog_dis = 1;
  always @(negedge clk) tog_dis <= cyc < 14;
  wire tog_a = cyc[0], tog_b = cyc[1] | cyc[0], tog_c = !cyc[0], tog_d = cyc[2] | !cyc[1];
  int tog_fby_pass = 0, tog_fby_fail = 0, tog_fbyd_pass = 0, tog_fbyd_fail = 0;
  int tog_unb_pass = 0, tog_unb_fail = 0, tog_and_pass = 0, tog_goto_pass = 0;
  assert property (@(posedge clk) disable iff (tog_dis) tog_a #-# tog_b [*1:2]) tog_fby_pass++;
  else tog_fby_fail++;
  assert property (@(posedge clk) disable iff (tog_dis) tog_a #=# tog_b [*1:2]) tog_fbyd_pass++;
  else tog_fbyd_fail++;
  assert property (@(posedge clk) disable iff (tog_dis) tog_a |=> tog_b ##[0:$] tog_c)
    tog_unb_pass++;
  else tog_unb_fail++;
  assert property (@(posedge clk) disable iff (tog_dis)
                   (tog_c throughout (tog_b ##1 tog_d)) and (tog_a |-> tog_d))
    tog_and_pass++;
  assert property (@(posedge clk) disable iff (tog_dis) tog_a |-> not (tog_b [->1]))
    tog_goto_pass++;
  // Under $assertfailoff from cyc 54, passes of other attempts on a failing tick still run
  int off_negv_fby_pass = 0, off_negv_fby_fail = 0, off_range_pass = 0, off_range_fail = 0;
  assert property (@(posedge clk) same_x #-# not (same_na [*2])) off_negv_fby_pass++;
  else off_negv_fby_fail++;
  assert property (@(posedge clk) same_a ##[1:2] same_d) off_range_pass++;
  else off_range_fail++;
  // An 'and' combiner's match on a failing tick may be the failing attempt's own
  int off_and_pass = 0, off_and_fail = 0;
  assert property (@(posedge clk)
      (same_c throughout (same_b ##1 same_x)) and (same_one ##2 same_c))
    off_and_pass++;
  else off_and_fail++;

  always @(negedge clk) begin
    if (cyc == 12) begin
      `checkd(imp_pass, 11);
      `checkd(imp_fail, 1);
      `checkd(chain_pass, 1);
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
      `checkd(neg_chain_fail, 1);
      `checkd(neg_chain_cover, 1);
      `checkd(neg_fin_pass, 2);
      `checkd(neg_fin_fail, 0);
      `checkd(neg_imp_pass, 2);
      `checkd(vacuous_pass, 12);
      `checkd(negated_vacuous_pass, 12);
      `checkd(case_fail, 2);
      `checkd(throughout_or_fail, 3);
      `checkd(inst_or_fail, 1);
      `checkd(inst_goto_fail, 3);
      `checkd(same_pass, 2);
      `checkd(same_fail, 10);
      `checkd(same_dis_fail, 8);
      `checkd(same_thr_fail, 10);
      `checkd(same_range_fail, 11);
      `checkd(same_pass_only, 2);
      `checkd(same_thr_pass_only, 0);
      `checkd(same_passoff, 0);
      `checkd(same_neg_and_pass, 11);
      `checkd(same_rep_range_fail, 7);
      `checkd(same_negk_pass, 0);
      `checkd(same_negk_pf_pass, 0);
      `checkd(same_negk_pf_fail, 11);
      `checkd(same_negk_fby_pass, 0);
      `checkd(same_negk_fby_fail, 11);
      `checkd(same_negk_goto_fail, 12);
      `checkd(same_negv_pass, 10);
      `checkd(same_negv_pf_pass, 10);
      `checkd(same_negv_pf_fail, 2);
      `checkd(same_negv_fby_pass, 4);
      `checkd(same_negv_fby_cover, 4);
      `checkd(same_nfby_pass, 6);
      `checkd(same_nfby_fail, 6);
      `checkd(same_nfbyd_pass, 6);
      `checkd(same_nfbyd_fail, 6);
      `checkd(same_neg_thr_pass, 10);
      `checkd(same_negu_pass, 10);
      `checkd(same_negu_fail, 1);
      `checkd(same_or_fail, 11);
      `checkd(same_nor_pass, 11);
      `checkd(same_nor_fail, 1);
      `checkd(same_and_pass, 1);
      `checkd(same_and_fail, 11);
      `checkd(same_nand_pass, 11);
      `checkd(same_nand_fail, 1);
      `checkd(same_nande_fail, 0);
      `checkd(same_nseqor_fail, 5);
      `checkd(same_orand_pass, 4);
      `checkd(same_orand_fail, 8);
      `checkd(same_norand_pass, 8);
      `checkd(same_norand_fail, 4);
      `checkd(same_andor_pass, 6);
      `checkd(same_andor_fail, 5);
      `checkd(same_and3_pass, 1);
      `checkd(same_and3_fail, 11);
      `checkd(same_nand3_pass, 11);
      `checkd(same_nand3_fail, 1);
      $assertvacuousoff;
    end
    else if (cyc == 54) begin
      `checkd(tog_fby_pass, 20);
      `checkd(tog_fby_fail, 20);
      `checkd(tog_fbyd_pass, 9);
      `checkd(tog_fbyd_fail, 20);
      `checkd(tog_unb_pass, 9);
      `checkd(tog_unb_fail, 10);
      `checkd(tog_and_pass, 0);
      `checkd(tog_goto_pass, 0);
      off_negv_fby_pass = 0;
      off_negv_fby_fail = 0;
      off_range_pass = 0;
      off_range_fail = 0;
      off_and_pass = 0;
      off_and_fail = 0;
      $assertfailoff;
    end
    else if (cyc == 96) begin
      `checkd(off_negv_fby_pass, 14);
      `checkd(off_negv_fby_fail, 0);
      `checkd(off_range_pass, 4);
      `checkd(off_range_fail, 0);
      `checkd(off_and_pass, 11);
      `checkd(off_and_fail, 0);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
