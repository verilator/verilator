// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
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

  function automatic int pop_label(ref int q[$]);
    return q.pop_front();
  endfunction

  initial begin : queue_selector_snapshot
    int q[$];
    bit hit;
    q = '{2, 1};
    case (q.size())
      pop_label(q): hit = 1;
      default: hit = 0;
    endcase
    `checkh(hit, 1);
    `checkh(q.size(), 1);
  end

  function automatic int mutate_case_selector(ref int value);
    value = 2;
    return 0;
  endfunction

  initial begin : case_selector_snapshot
    int selector;
    int hit;
    selector = 1;
    // The selector is sampled before the first item changes its source variable.
    case (selector + 1)
      mutate_case_selector(selector): hit = 10;
      3: hit = 20;
      default: hit = 30;
    endcase
    `checkh(hit, 30);
    `checkh(selector, 2);
  end

  initial begin
    // Preserve the selected wildcard arm while evaluating its predicate once.
    begin : conditional_wildcard_arm
      bit q[$];
      bit hit;
      q = '{1'b1, 1'b0};
      casez (2'b10)
        (q.pop_front() ? 2'b?0 : 2'b01): hit = 1'b1;
        default: hit = 1'b0;
      endcase
      `checkh(hit, 1'b1);
      `checkh(q.size(), 1);
      `checkh(q[0], 1'b0);
    end

    begin : conditional_wildcard_side_effects
      bit [1:0] labels[$];
      bit controls[$];
      bit hit;
      labels = '{2'b01, 2'b11};
      for (int i = 0; i < 2; i++) begin
        casez (2'b10)
          (i == 0 ? 2'b?0 : labels.pop_front()): hit = 1;
          default: hit = 0;
        endcase
        `checkh(hit, i == 0);
        `checkh(labels.size(), 2 - i);
      end
      controls = '{1, 0};
      casez (2'b11)
        (controls.pop_front() ? labels.pop_front() : 2'b?0): hit = 1;
        default: hit = 0;
      endcase
      `checkh(hit, 1'b1);
      `checkh(controls.size(), 1);
      `checkh(labels.size(), 0);
    end

    begin : unknown_control
      bit labels[$];
      bit hit;
      labels = '{1'b0};
      // Both arms are false: the two-state queue element cannot be X.
      case (1'b0)
        // verilator lint_off CASEWITHX
        (1'bx ? labels[0] === 1'bx : labels.pop_front()): hit = 1;
        // verilator lint_on CASEWITHX
        default: hit = 0;
      endcase
      `checkh(hit, 1'b1);
    end

    // Snapshot the selector before a constructor-hidden mutation in a nonmatching item.
    begin : constructor_selector_snapshot
      typedef bit [2:0] Q[$];
      Q q;
      Q want;
      bit hit;
      q = '{3'd1, 3'd2, 3'd3};
      want = '{3'd1};
      case (q.size())
        (want == Q'{q.pop_front()} ? 10 : 20): hit = 1'b0;
        3: hit = 1'b1;
        default: hit = 1'b0;
      endcase
      `checkh(hit, 1'b1);
      `checkh(q.size(), 2);
    end
  end

  task automatic check_task_selector_snapshot();
    int selector = 1;
    bit hit;
    case (selector + 1)
      mutate_case_selector(selector), 2: hit = 1;
      default: hit = 0;
    endcase
    `checkh(hit, 1'b1);
    `checkh(selector, 2);
  endtask

  initial check_task_selector_snapshot();

  function automatic real recursive_case_label(bit outer_call);
    real selector = outer_call ? 2.5 : 1.5;
    // The inner call must not overwrite the outer call's sampled selector.
    case (selector)
      (outer_call ? recursive_case_label(0) : 1.5): return outer_call ? 5.5 : 2.5;
      default: return 0.0;
    endcase
  endfunction

  initial begin
    real label_value;
    label_value = recursive_case_label(1);
    `checkh(label_value == 5.5, 1'b1);
  end

  initial begin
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
