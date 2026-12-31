// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain, for
// any use, without warranty, 2026 by Wilson Snyder.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Test iff (enable) guard: sampling is gated by the enable condition.
// Covers iff on explicit value bins, default bin, array bins,
// simple 2-step transition, and 3-step transition.
// A false guard disables sampling entirely: the coverpoint expression is not
// evaluated, no bin of any kind counts or errors, and transitions skip the sample.
// Also covers coverpoint iff propagation into crosses and cross-level iff guards.
//
// Also covers compound iff expressions (&&, ||, unary !, bit/part-select,
// relational compare, parenthesized bitwise, and a concatenation-valued
// coverpoint with a compound iff).  Previously any iff that was not a bare
// reference or a unary ! tripped an internal error ("Unexpected '...'
// expression under 'COVERPOINT'") because the iff child was widthed with no
// context.

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkr(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got=%f exp=%f\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class CrossIffEmbedded;
  bit a;
  bit b;
  bit enabled;

  // Bin- and cross-level iff using an enclosing class member.
  covergroup cg;
    cp_a: coverpoint a {
      bins one = {1} iff (this.enabled);
    }
    cp_b: coverpoint b {
      bins one = {1};
    }
    cross_ab: cross cp_a, cp_b iff (this.enabled);
  endgroup

  function new();
    cg = new;
  endfunction

  function void observe(bit next_a, bit next_b, bit next_enabled);
    a = next_a;
    b = next_b;
    enabled = next_enabled;
    cg.sample();
  endfunction
endclass

class InsideImpure;
  int value;
  int calls;  // Evaluations of next()

  function int next();
    ++calls;
    return value;
  endfunction

  // 'inside' of an impure operand in coverpoint, bin and cross expressions
  covergroup cg;
    cp_expr: coverpoint (next() inside {3, 5}) {
      bins hit = {1};
    }
    cp_iff: coverpoint value iff (next() inside {3, 5}) {
      bins three = {3};
      bins five = {5};
    }
    cp_bin: coverpoint value {
      bins five = {5} iff (next() inside {5, 6});
    }
    cr: cross cp_iff, cp_bin iff (next() inside {5, 7});
  endgroup

  function new();
    cg = new;
  endfunction

  function void observe(int next_value);
    value = next_value;
    cg.sample();
  endfunction
endclass

module t;
  logic enable;
  int value;
  int calls;  // Evaluations of guarded_expression()

  function automatic int guarded_expression(int result);
    ++calls;
    return result;
  endfunction

  // Signals for the compound-iff covergroups below
  logic m_is_read;
  logic [3:0] m_be;
  logic [1:0] m_a;
  logic [1:0] m_b;
  int count;
  logic [3:0] bin_value;
  bit point_enable;
  bit bin_enable;
  logic [2:0] bin_mask;

  // iff on explicit value bins
  covergroup cg_iff;
    cp_value: coverpoint value iff (enable) {
      bins disabled_lo = {1};
      bins disabled_hi = {2};
      bins enabled_lo = {3};
      bins enabled_hi = {4};
    }
  endgroup

  // iff on default bin
  covergroup cg_default_iff;
    cp: coverpoint value iff (enable) {
      bins known = {10};
      bins def = default;  // default bin with coverpoint-level iff
    }
  endgroup

  // iff on array bins
  covergroup cg_array_iff;
    cp: coverpoint value iff (enable) {
      bins arr[] = {5, 6, 7};  // array bins, all gated by iff
    }
  endgroup

  // iff on 2-step transition
  covergroup cg_trans2_iff;
    cp: coverpoint value iff (enable) {
      bins t2 = (1 => 2);
    }
  endgroup

  // iff on 3-step transition
  covergroup cg_trans3_iff;
    cp: coverpoint value iff (enable) {
      bins t3 = (1 => 2 => 3);
    }
  endgroup

  // A false iff guard: the coverpoint expression is not evaluated
  covergroup cg_eval_iff;
    cp: coverpoint guarded_expression(
        1
    ) iff (0) {
      bins one = {1};
    }
  endgroup

  // A sample with a false iff guard neither starts, breaks, nor ends a transition: it updates
  // neither the previous value nor the sequence state
  covergroup cg_trans_gap_iff;
    cp_t2: coverpoint guarded_expression(
        value
    ) iff (enable) {
      bins t2 = (1 => 2);
    }
    cp_t3: coverpoint value iff (enable) {
      bins t3 = (1 => 2 => 3);
    }
  endgroup

  // A false iff guard disables sampling of each kind of bin: the coverpoint expression is not
  // evaluated, no bin counts, and no illegal bin errors
  covergroup cg_kinds_iff;
    // A sized array of bins
    cp_sized: coverpoint guarded_expression(
        value
    ) iff (enable) {
      bins sized[2] = {[4 : 7]};
    }
    // A sized array of illegal bins
    cp_illegal: coverpoint guarded_expression(
        value
    ) iff (enable) {
      bins legal = {[4 : 7]};
      illegal_bins illegal[2] = {[0 : 3]};
    }
    // An excluded value
    cp_ignore: coverpoint guarded_expression(
        value
    ) iff (enable) {
      bins legal = {[4 : 7]};
      ignore_bins ignored = {5};
    }
    // A default bin, holding no value of a sized array of bins
    cp_default: coverpoint guarded_expression(
        value
    ) iff (enable) {
      bins sized[2] = {[4 : 7]};
      bins others = default;
    }
  endgroup

  // --- compound iff expressions ---

  // unary ! combined with && and a bit-select, on a concatenation-valued
  // coverpoint expression -- the exact reported shape.
  covergroup cg_and;
    cp_concat: coverpoint {
      m_a[0], m_b[0]
    } iff (!m_is_read && m_be[0]) {
      bins b00 = {2'b00};
      bins b01 = {2'b01};
      bins b10 = {2'b10};
      bins b11 = {2'b11};
    }
  endgroup

  // logical || guard
  covergroup cg_or;
    cp: coverpoint count iff (m_be[0] || m_be[1]) {
      bins lo = {1};
      bins hi = {2};
    }
  endgroup

  // part-select compare guard
  covergroup cg_part;
    cp: coverpoint count iff (m_be[3:0] != 0) {
      bins one = {1};
    }
  endgroup

  // relational compare guard
  covergroup cg_rel;
    cp: coverpoint count iff (count > 3) {
      bins five = {5};
      bins two = {2};
    }
  endgroup

  // parenthesized bitwise guard
  covergroup cg_bitw;
    cp: coverpoint count iff ((m_a & m_b) == 2'b10) {
      bins seven = {7};
    }
  endgroup

  // coverpoint-level iff only; the cross has no guard
  covergroup cg_cross_coverpoint_iff with function sample (
      bit a, bit b, bit enable_a, bit enable_b
  );
    cp_a: coverpoint a iff (enable_a) {
      bins one = {1};
    }
    cp_b: coverpoint b iff (enable_b) {
      bins one = {1};
    }
    cross_ab: cross cp_a, cp_b;
  endgroup

  // coverpoint-level and cross-level iff together
  covergroup cg_cross_iff with function sample (
      bit a, bit b, bit enable_a, bit enable_b, bit enable_cross
  );
    cp_a: coverpoint a iff (enable_a) {
      bins one = {1};
    }
    cp_b: coverpoint b iff (enable_b) {
      bins one = {1};
    }
    cross_ab: cross cp_a, cp_b iff (enable_cross && (a == b));
  endgroup

  // cross-level iff only; also exercise an unnamed cross
  covergroup cg_cross_iff_unnamed with function sample (bit a, bit b, bit disable_cross);
    cp_a: coverpoint a {
      bins one = {1};
    }
    cp_b: coverpoint b {
      bins one = {1};
    }
    cross cp_a, cp_b iff (!disable_cross) {}
  endgroup

  covergroup cg_state_bin_iff;
    cp: coverpoint bin_value iff (point_enable) {
      bins scalar = {2} iff (bin_enable);
      bins values[] = {0, 1} iff (bin_enable && bin_mask[0]);
      bins grouped = {3, 4} iff (bin_enable && (bin_mask[2:1] != 0));
      wildcard bins wild = {4'b01?1} iff (bin_enable && !(bin_mask[2] == 0));
      ignore_bins ignored = {8} iff (bin_enable);
      wildcard ignore_bins wild_ignored = {4'b10?1} iff (bin_enable && bin_mask[1]);
      illegal_bins illegal = {12} iff (bin_enable);
      wildcard illegal_bins wild_illegal = {4'b11?1} iff (bin_enable && bin_mask[2]);
    }
  endgroup

  covergroup cg_bin_cross with function sample (bit a, bit b, bit enable_a, bit enable_b);
    cp_a: coverpoint a {
      bins one = {1} iff (enable_a);
    }
    cp_b: coverpoint b {
      bins one = {1} iff (enable_b);
    }
    cross_ab: cross cp_a, cp_b;
  endgroup

  // iff on a default bin, which holds the values in no other bins: it counts them, and if
  // illegal errors on them, only while its guard is true (IEEE 1800-2023 19.5)
  covergroup cg_default_bin_iff with function sample (bit [2:0] value, bit enable);
    cp_bins: coverpoint value {
      bins low = {[0 : 1]};
      ignore_bins seven = {7};
      bins others = default iff (enable && value != 6);
    }
    cp_illegal: coverpoint value {
      bins low = {[0 : 3]};
      ignore_bins high = {[5 : 7]};
      illegal_bins others = default iff (enable);
    }
  endgroup

  cg_iff cg1 = new;
  cg_default_iff cg2 = new;
  cg_array_iff cg3 = new;
  cg_trans2_iff cg4 = new;
  cg_trans3_iff cg5 = new;
  cg_eval_iff eval_iff = new;
  cg_trans_gap_iff trans_gap = new;
  cg_kinds_iff kinds = new;
  cg_and ca = new;
  cg_or co = new;
  cg_part cpp = new;
  cg_rel cr = new;
  cg_bitw cb = new;
  cg_cross_coverpoint_iff cxc = new;
  cg_cross_iff cx = new;
  cg_cross_iff_unnamed cxu = new;
  CrossIffEmbedded cxe = new;
  InsideImpure inside_impure = new;
  cg_state_bin_iff state_bins = new;
  cg_bin_cross cxb = new;
  cg_default_bin_iff default_bin_iff = new;

  initial begin
    cxc.sample(1, 1, 0, 1);
    cxc.sample(1, 1, 1, 0);
    cxc.sample(1, 1, 1, 1);
    cx.sample(1, 1, 0, 1, 1);
    cx.sample(1, 1, 1, 0, 1);
    cx.sample(1, 1, 1, 1, 0);
    cx.sample(1, 1, 1, 1, 1);
    cxu.sample(1, 1, 1);
    cxu.sample(1, 1, 0);
    cxe.observe(1, 1, 0);
    cxe.observe(1, 1, 1);
    inside_impure.observe(4);
    `checkd(inside_impure.calls, 4);  // Evaluated once per item and sample
    inside_impure.observe(3);
    `checkd(inside_impure.calls, 8);
    inside_impure.observe(5);
    `checkd(inside_impure.calls, 12);

    cxb.sample(1, 1, 0, 0);
    `checkr(cxb.get_inst_coverage(), 0.0);
    cxb.sample(1, 1, 1, 0);
    cxb.sample(1, 1, 0, 1);
    `checkr(cxb.get_inst_coverage() < 100.0, 1);
    cxb.sample(1, 1, 1, 1);
    `checkr(cxb.get_inst_coverage(), 100.0);
    cxb.sample(1, 1, 0, 0);

    // IEEE 1800-2023 19.5.1: iff gates sampling, not bin construction.
    point_enable = 1;
    bin_enable = 0;
    bin_mask = 3'b111;
    for (int i = 0; i < 8; ++i) begin
      bin_value = 4'(i);
      state_bins.sample();
    end
    `checkr(state_bins.get_inst_coverage(), 0.0);
    for (int i = 8; i < 16; ++i) begin
      bin_value = 4'(i);
      state_bins.sample();
    end
    point_enable = 0;
    bin_enable = 1;
    for (int i = 0; i < 16; ++i) begin
      bin_value = 4'(i);
      state_bins.sample();
    end
    `checkr(state_bins.get_inst_coverage(), 0.0);
    point_enable = 1;
    for (int i = 0; i < 12; ++i) begin
      bin_value = 4'(i);
      state_bins.sample();
    end
    `checkr(state_bins.get_inst_coverage(), 100.0);

    // default_bin_iff: no default bin counts or errors while its guard is false
    for (int i = 0; i < 8; ++i) default_bin_iff.sample(3'(i), 0);
    for (int i = 0; i < 8; ++i) begin
      if (i != 4) default_bin_iff.sample(3'(i), 1);  // 4 is cp_illegal's default value
    end
    `checkr(default_bin_iff.get_inst_coverage(), 100.0);

    // Sample disabled_lo and disabled_hi with enable=0 -- must not be recorded
    enable = 0;
    value = 1;
    cg1.sample();
    value = 2;
    cg1.sample();
    `checkr(cg1.get_inst_coverage(), 0.0);

    // Sample enabled_lo and enabled_hi with enable=1 -- must be recorded
    enable = 1;
    value = 3;
    cg1.sample();
    `checkr(cg1.get_inst_coverage(), 25.0);
    value = 4;
    cg1.sample();
    `checkr(cg1.get_inst_coverage(), 50.0);

    // cg2: default bin -- enable=1 lets known and default through
    enable = 1;
    value = 10;
    cg2.sample();  // hits 'known'
    `checkr(cg2.get_inst_coverage(),
            100.0);  // 1/1: only 'known' counts (default excluded, LRM 19.5)
    value = 99;
    cg2.sample();  // hits 'def' (default)
    `checkr(cg2.get_inst_coverage(), 100.0);
    enable = 0;
    value = 99;
    cg2.sample();  // gated by iff -- must NOT hit 'def'
    `checkr(cg2.get_inst_coverage(), 100.0);

    // cg3: array bins with iff (3 bins: arr[5], arr[6], arr[7])
    // 1/3 hit -> 33.3% (not a clean binary fraction; no checkr)
    enable = 1;
    value = 5;
    cg3.sample();  // arr[5] hit
    enable = 0;
    value = 6;
    cg3.sample();  // gated

    // cg4: 2-step transition with iff
    enable = 1;
    value = 1;
    cg4.sample();
    `checkr(cg4.get_inst_coverage(), 0.0);
    value = 2;
    cg4.sample();  // (1=>2) hit with enable=1
    `checkr(cg4.get_inst_coverage(), 100.0);
    enable = 0;
    value = 1;
    cg4.sample();
    value = 2;
    cg4.sample();  // (1=>2) gated by iff
    `checkr(cg4.get_inst_coverage(), 100.0);

    // cg5: 3-step transition with iff
    enable = 1;
    value = 1;
    cg5.sample();
    value = 2;
    cg5.sample();  // mid-sequence, enable=1
    enable = 0;
    value = 3;
    cg5.sample();  // iff is disabled at step 3 - the sample is ignored, so no hit
    `checkr(cg5.get_inst_coverage(), 0.0);
    enable = 1;
    value = 1;
    cg5.sample();
    value = 2;
    cg5.sample();
    value = 3;
    cg5.sample();  // (1=>2=>3) fully hit with enable=1
    `checkr(cg5.get_inst_coverage(), 100.0);

    // eval_iff: the guarded coverpoint expression must not be evaluated
    calls = 0;
    eval_iff.sample();
    `checkd(calls, 0);
    `checkr(eval_iff.get_inst_coverage(), 0.0);

    // trans_gap: samples with enable=0 are ignored by both transitions
    enable = 1;
    value = 5;
    trans_gap.sample();
    enable = 0;
    value = 1;
    trans_gap.sample();  // does not start (1=>2)
    enable = 1;
    value = 2;
    trans_gap.sample();
    `checkr(trans_gap.get_inst_coverage(), 0.0);
    value = 1;
    trans_gap.sample();
    enable = 0;
    value = 5;
    trans_gap.sample();  // breaks neither (1=>2) nor (1=>2=>3)
    enable = 1;
    value = 2;
    trans_gap.sample();  // (1=>2) hit
    `checkr(trans_gap.get_inst_coverage(), 50.0);
    enable = 0;
    value = 3;
    trans_gap.sample();  // does not end (1=>2=>3)
    `checkr(trans_gap.get_inst_coverage(), 50.0);
    enable = 1;
    trans_gap.sample();  // (1=>2=>3) hit
    `checkr(trans_gap.get_inst_coverage(), 100.0);
    `checkd(calls, 5);  // Evaluated once per sample with enable=1

    // kinds: samples with enable=0, even of illegal values, are neither evaluated nor counted
    calls = 0;
    enable = 0;
    for (int i = 0; i < 9; ++i) begin
      value = i;
      kinds.sample();
    end
    `checkd(calls, 0);
    `checkr(kinds.get_inst_coverage(), 0.0);
    enable = 1;
    value = 5;
    kinds.sample();  // excluded from cp_ignore's bins
    `checkr(kinds.get_inst_coverage(), 50.0);
    value = 4;
    kinds.sample();
    value = 6;
    kinds.sample();
    value = 8;
    kinds.sample();  // cp_default's default bin
    `checkr(kinds.get_inst_coverage(), 100.0);
    `checkd(calls, 16);  // Evaluated once per coverpoint and sample with enable=1

    // --- compound iff expressions ---
    // cg_and: guard true -> {0,1}=2'b01 sampled into b01
    m_is_read = 0;
    m_be = 4'b0001;
    m_a = 2'b10;
    m_b = 2'b11;  // m_a[0]=0,m_b[0]=1 -> 2'b01
    ca.sample();  // b01 hit
    `checkr(ca.get_inst_coverage(), 25.0);
    m_is_read = 1;
    m_a = 2'b11;
    m_b = 2'b11;  // guard false -> gated
    ca.sample();
    `checkr(ca.get_inst_coverage(), 25.0);

    // cg_or: guard true via bit1
    m_be = 4'b0010;
    count = 1;
    co.sample();  // lo hit
    `checkr(co.get_inst_coverage(), 50.0);
    m_be = 4'b0000;
    count = 2;
    co.sample();  // gated
    `checkr(co.get_inst_coverage(), 50.0);

    // cg_part: part-select != 0
    m_be = 4'b1000;
    count = 1;
    cpp.sample();  // one hit
    `checkr(cpp.get_inst_coverage(), 100.0);
    m_be = 4'b0000;
    count = 1;
    cpp.sample();  // gated
    `checkr(cpp.get_inst_coverage(), 100.0);

    // cg_rel: count > 3
    count = 5;
    cr.sample();  // five hit (5>3)
    `checkr(cr.get_inst_coverage(), 50.0);
    count = 2;
    cr.sample();  // two gated (2>3 false)
    `checkr(cr.get_inst_coverage(), 50.0);

    // cg_bitw: (m_a & m_b) == 2'b10
    m_a = 2'b10;
    m_b = 2'b11;
    count = 7;
    cb.sample();  // seven hit
    `checkr(cb.get_inst_coverage(), 100.0);
    m_a = 2'b00;
    m_b = 2'b11;
    count = 7;
    cb.sample();  // gated
    `checkr(cb.get_inst_coverage(), 100.0);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
