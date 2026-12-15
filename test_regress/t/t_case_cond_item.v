// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface CaseNullableIf;
endinterface

module t(input bit opaque_class_pick);
  CaseNullableIf nullable_if();
  class Base;
  endclass
  class A extends Base;
  endclass
  class B extends Base;
  endclass
  Base opaque_class_a;
  Base opaque_class_b;
  bit opaque_class_null_hit;

  logic [6:0] data;
  logic [6:0] result;
  logic [2:0] index;
  logic match_zero;
  logic match_one;
  logic match_x;
  logic match_z;
  logic match_cond_plain;
  logic match_cond_x;
  logic match_cond_z;
  logic match_cond_inside;
  logic match_cond_range;
  logic match_range_bounds;
`ifdef VERILATOR
  int format_calls /*verilator public_flat_rw*/;
`endif

  always_comb begin
    // The retained loop makes the select's bounds check a conditional case item.
    for (int i = 0; i < 7; i++) begin
      unique case (1'b1)
        // verilator lint_off CASEWITHX
        data[i]: result[i] = 1'b1;
        // verilator lint_on CASEWITHX
        default: result[i] = 1'b0;
      endcase
    end
    case (1'b0)
      // verilator lint_off CASEWITHX
      data[index]: match_zero = 1'b1;
      // verilator lint_on CASEWITHX
      default: match_zero = 1'b0;
    endcase
    case (1'b1)
      // verilator lint_off CASEWITHX
      data[index]: match_one = 1'b1;
      // verilator lint_on CASEWITHX
      default: match_one = 1'b0;
    endcase
    // verilator lint_off CASEX
    casex (1'b1)
      // verilator lint_on CASEX
      data[index]: match_x = 1'b1;
      default: match_x = 1'b0;
    endcase
    casez (1'b1)
      // verilator lint_off CASEWITHX
      data[index]: match_z = 1'b1;
      // verilator lint_on CASEWITHX
      default: match_z = 1'b0;
    endcase
    case (2'b10)
      // verilator lint_off CASEWITHX
      (index == 7 ? 2'b?0 : index == 0 ? 2'bx0 : data[1:0]): match_cond_plain = 1'b1;
      // verilator lint_on CASEWITHX
      default: match_cond_plain = 1'b0;
    endcase
    // verilator lint_off CASEX
    casex (2'b10)
      // verilator lint_on CASEX
      (index == 7 ? 2'b?0 : index == 0 ? 2'bx0 : data[1:0]): match_cond_x = 1'b1;
      default: match_cond_x = 1'b0;
    endcase
    casez (2'b10)
      // verilator lint_off CASEWITHX
      (index == 7 ? 2'b?0 : index == 0 ? 2'bx0 : data[1:0]): match_cond_z = 1'b1;
      // verilator lint_on CASEWITHX
      default: match_cond_z = 1'b0;
    endcase
    case (2'b10) inside
      // verilator lint_off CASEWITHX
      (index == 7 ? 2'b?0 : index == 0 ? 2'bx0 : data[1:0]): match_cond_inside = 1'b1;
      // verilator lint_on CASEWITHX
      default: match_cond_inside = 1'b0;
    endcase
    case (1'b1)
      (index[0] ? (data[2:0] inside {[3'd1 : 3'd3]}) : data[4]): match_cond_range = 1'b1;
      default: match_cond_range = 1'b0;
    endcase
    case (data[2:0]) inside
      [(index[0] ? 3'd1 : 3'd4) : (index[0] ? 3'd3 : 3'd5)]: match_range_bounds = 1'b1;
      default: match_range_bounds = 1'b0;
    endcase
  end

  initial begin
    begin
      bit q[$];
      int sideeffect;
      q = '{1'b1, 1'b0};
      casez (2'b10)
        // verilator lint_off SIDEEFFECT
        (q.pop_front() ? 2'b?0 : 2'b01): sideeffect = 1;
        // verilator lint_on SIDEEFFECT
        default: sideeffect = 2;
      endcase
      `checkh(sideeffect, 1);
      `checkh(q.size(), 1);
    end

    begin
      bit [1:0] q[$];
      bit hit;
      q = '{2'b01};
      for (int i = 0; i < 3; i++) begin
        casez (i == 0 ? 2'b00 : 2'b10)
          ((i[1] && q.size() != 0) ? q.pop_front() : 2'b?0): hit = 1'b1;
          default: hit = 1'b0;
        endcase
        `checkh(hit, i != 2);
        `checkh(q.size(), i < 2 ? 1 : 0);
      end
    end

    // A skipped item consumes nothing; a reached reduction consumes one value per element.
    begin
      int a[];
      int q[$];
      int hit;
      a = '{1, 1};
      for (int i = 0; i < 2; ++i) begin
        q = '{1, 0, 7};
        casez ({i[0], 2'b10})
          {1'b0, 2'b10}: hit = 10;
          {1'b1, ((a.sum() with (int'($sformatf("%0d:%0d", item, q.pop_front()) == "1:1"))) != 0
                  ? 2'b1? : 2'b?1)}: hit = 20;
          default: hit = 30;
        endcase
        `checkh(hit, i[0] ? 20 : 10);
        `checkh(q.size(), i[0] ? 1 : 3);
        if (i[0]) `checkh(q[0], 7);
      end
    end

    // Aggregate constructor values are sampled once even when a case predicate needs a mask.
    begin : aggregate_item_once
      typedef bit [2:0] Q[$];
      Q q;
      Q want;
      bit hit;
      q = '{3'd1, 3'd2, 3'd3};
      want = '{3'd1};
      case (3'b110)
        {1'b1, ((want == Q'{q.pop_front()}) ? 2'b10 : 2'b01)}: hit = 1'b1;
        q.pop_front(): hit = 1'b0;
        default: hit = 1'b0;
      endcase
      `checkh(hit, 1'b1);
      `checkh(q.size(), 2);
    end

    // Casez retains one constructor-item value for both equal and unequal masks.
    begin : aggregate_item_masks
      typedef bit [2:0] Q[$];
      Q q;
      Q want;
      bit hit;
      want = '{3'd1};
      q = '{3'd1, 3'd2};
      casez (3'b110)
        {1'b1, ((want == Q'{q.pop_front()}) ? 2'b?0 : 2'b?1)}: hit = 1'b1;
        default: hit = 1'b0;
      endcase
      `checkh(hit, 1'b1);
      `checkh(q.size(), 1);
      q = '{3'd1, 3'd2};
      casez (3'b110)
        {1'b1, ((want == Q'{q.pop_front()}) ? 2'b1? : 2'b?1)}: hit = 1'b1;
        default: hit = 1'b0;
      endcase
      `checkh(hit, 1'b1);
      `checkh(q.size(), 1);
    end

    // A previously matched case item must not evaluate a later aggregate predicate.
    begin : aggregate_item_skipped_later
      typedef bit [2:0] Q[$];
      Q q;
      Q want;
      bit hit;
      q = '{3'd1, 3'd2};
      want = '{3'd1};
      casez (3'b110)
        3'b110: hit = 1'b1;
        {1'b1, ((want == Q'{q.pop_front()}) ? 2'b1? : 2'b?1)}: hit = 1'b0;
        default: hit = 1'b0;
      endcase
      `checkh(hit, 1'b1);
      `checkh(q.size(), 2);
    end


    begin
      process p;
      string before_draws;
      string after_draws;
      bit a[];
      bit hit;
      bit expected_hit;
      a = '{1'b0, 1'b1};
      p = process::self();
      before_draws = p.get_randstate();
      expected_hit = a[0] ^ 1'($urandom());
      expected_hit ^= a[1] ^ 1'($urandom());
      after_draws = p.get_randstate();
      p.set_randstate(before_draws);
      casez (3'b110)
        {1'b1, ((a.xor() with (item ^ 1'($urandom()))) ? 2'b1? : 2'b?1)}: hit = 1;
        default: hit = 0;
      endcase
      `checkh(hit, expected_hit);
      `checkh(p.get_randstate() == after_draws, 1'b1);
    end

`ifdef VERILATOR
    begin
      bit hit;
      format_calls = -2;
      casez (3'b110)
        {1'b1, (($sformatf("%0d", $signed($c32("(++", format_calls, ")"))) == "-1")
                ? 2'b1? : 2'b?1)}: hit = 1;
        default: hit = 0;
      endcase
      `checkh(hit, 1'b1);
      `checkh(format_calls, -1);
    end
    begin
      string names[$];
      bit hit;
      names = '{"case_predicate"};
      format_calls = -1;
      casez (3'b110)
        {1'b1, (($test$plusargs(names[$c32("(++", format_calls, ")")]) != 0)
                ? 2'b1? : 2'b?1)}: hit = 1;
        default: hit = 0;
      endcase
      `checkh(hit, $test$plusargs("case_predicate") != 0);
      `checkh(format_calls, 0);
    end
`endif

    // Conditional queue items compare each selected compatible bound without forming a C++ ternary.
    begin : conditional_queue_bounds
      int a[$:1];
      int b[$:3];
      bit outer_pick;
      bit inner_pick;
      bit hit;
      a = '{1};
      b = '{2};
      for (int i = 0; i < 2; ++i) begin
        outer_pick = i[0];
        case (b)
          (outer_pick ? a : b): hit = 1'b1;
          default: hit = 1'b0;
        endcase
        `checkh(hit, !outer_pick);
        for (int j = 0; j < 2; ++j) begin
          inner_pick = j[0];
          case (a)
            (outer_pick ? b : (inner_pick ? b : a)): hit = 1'b1;
            default: hit = 1'b0;
          endcase
          `checkh(hit, !(outer_pick || inner_pick));
        end
      end
    end


    begin
      Base s;
      A a;
      A derived_s;
      B b;
      bit pick;
      bit hit;
      bit derived_hit;
      bit null_selector_hit;
      bit null_item_hit;
      a = new();
      b = new();
      s = a;
      derived_s = a;
      for (int i = 0; i < 2; i++) begin
        pick = i[0];
        case (s)
          (pick ? a : b): hit = 1'b1;
          default: hit = 1'b0;
        endcase
        `checkh(hit, i[0]);
        case (derived_s)
`ifdef VERILATOR
          (pick ? a : b): derived_hit = 1'b1;
`else
          (Base'(pick ? a : b)): derived_hit = 1'b1;
`endif
          default: derived_hit = 1'b0;
        endcase
        `checkh(derived_hit, i[0]);
        case (pick ? null : null)
          (pick ? a : b): null_selector_hit = 1'b1;
          default: null_selector_hit = 1'b0;
        endcase
        `checkh(null_selector_hit, 1'b0);
        case (s)
          (pick ? null : null), (pick ? a : b): null_item_hit = 1'b1;
          default: null_item_hit = 1'b0;
        endcase
        `checkh(null_item_hit, i[0]);
      end
    end

    // A top input preserves the conditional class selector through case analysis.
    begin : opaque_class_selector
      opaque_class_a = new();
      opaque_class_b = new();
      opaque_class_null_hit = 1'b0;
      unique0 case (opaque_class_pick ? opaque_class_a : opaque_class_b)
        null: $fatal(1, "non-null handle matched null");
      endcase
      unique0 case (opaque_class_pick ? opaque_class_a : null)
        null: opaque_class_null_hit = 1'b1;
      endcase
      `checkh(opaque_class_null_hit, !opaque_class_pick);
    end
`define check_null_case(selector, item) \
      case (selector) \
        item: ; \
        default: `stop; \
      endcase
    begin : nullable_case_pairs
      typedef chandle NullableChandle;
      NullableChandle chandle_handle;
      Base class_handle;
      virtual CaseNullableIf vif;
      bit pick;

      pick = 1'b0;
      `check_null_case(chandle_handle, null)
      `check_null_case(null, chandle_handle)
      `check_null_case(null, null)
      `check_null_case(pick ? null : null, null)
      `check_null_case(null, (pick ? null : null))
      `check_null_case(class_handle, null)
      `check_null_case(null, class_handle)
      `check_null_case(vif, null)
      `check_null_case(null, vif)
      `check_null_case(vif, (pick ? null : null))
      `check_null_case(pick ? null : null, vif)
      vif = nullable_if;
      case (vif)
        null: `stop;
        default: ;
      endcase
    end
`undef check_null_case

    for (int sample = 0; sample < 128; sample ++) begin
      data = 7'(sample);
      for (int j = 0; j < 8; j++) begin
        index = 3'(j);
        #1;
        `checkh(result, data);
        if (j < 7) begin
          `checkh(match_zero, !data[j]);
          `checkh(match_one, data[j]);
          `checkh(match_x, data[j]);
          `checkh(match_z, data[j]);
        end
        else begin
          `checkh(match_zero, 1'b0);
          `checkh(match_one, 1'b0);
          `checkh(match_x, 1'b1);
          `checkh(match_z, 1'b0);
        end
        `checkh(match_cond_plain, j != 7 && j != 0 && data[1:0] == 2'b10);
        `checkh(match_cond_x, j == 7 || j == 0 || data[1:0] == 2'b10);
        `checkh(match_cond_z, j == 7 || (j != 0 && data[1:0] == 2'b10));
        `checkh(match_cond_inside, j == 7 || j == 0 || data[1:0] == 2'b10);
        `checkh(match_cond_range, j[0] ? (data[2:0] >= 1 && data[2:0] <= 3) : data[4]);
        `checkh(match_range_bounds,
                j[0] ? (data[2:0] >= 1 && data[2:0] <= 3) : (data[2:0] >= 4 && data[2:0] <= 5));
      end
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
