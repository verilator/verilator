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
      int q[$];
      bit hit;
      q = '{3, 2, 1};
      case (q.size())
        q.pop_front(): hit = 1'b1;
        default: hit = 1'b0;
      endcase
      `checkh(hit, 1'b1);
      `checkh(q.size(), 2);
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
        casez (3'b110)
          {~i[0], 2'b10}: hit = 10;
          ((a.sum() with (int'($sformatf("%0d:%0d", item, q.pop_front()) == "1:1"))) != 0
           ? 3'b11? : 3'b1?1): hit = 20;
          default: hit = 30;
        endcase
        `checkh(hit, i[0] ? 20 : 10);
        `checkh(q.size(), i[0] ? 1 : 3);
        if (i[0]) `checkh(q[0], 7);
      end
    end

    // Aggregate constructor items are sampled once.
    begin : aggregate_item_once
      typedef bit [2:0] Q[$];
      Q q;
      Q want;
      bit hit;
      q = '{3'd1, 3'd2, 3'd3};
      want = '{3'd1};
      case (3'b110)
        (want == Q'{q.pop_front()} ? 3'b110 : 3'b101): hit = 1'b1;
        q.pop_front(): hit = 1'b0;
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
        ((a.xor() with (item ^ 1'($urandom()))) ? 3'b11? : 3'b1?1): hit = 1;
        default: hit = 0;
      endcase
      `checkh(hit, expected_hit);
      `checkh(p.get_randstate() == after_draws, 1'b1);
    end
  end

  initial begin
    int format_calls /*verilator public_flat_rw*/;
    bit hit;
    format_calls = -2;
    casez (2'b10)
      (($sformatf("%0d", $signed($c32("(++", format_calls, ")"))) == "-1")
       ? 2'b1? : 2'b?1): hit = 1;
      default: hit = 0;
    endcase
    `checkh(hit, 1'b1);
    `checkh(format_calls, -1);
  end

  initial begin
    int format_calls /*verilator public_flat_rw*/;
    string names[$];
    bit hit;
    names = '{"case_predicate"};
    format_calls = -1;
    casez (2'b10)
      (($test$plusargs(names[$c32("(++", format_calls, ")")]) != 0)
       ? 2'b1? : 2'b?1): hit = 1;
      default: hit = 0;
    endcase
    `checkh(hit, $test$plusargs("case_predicate") != 0);
    `checkh(format_calls, 0);
  end

  initial begin
    int q[$];
    bit hit;
    q = '{7};
    case (32'd0)
      $c32("(false ? ", q.pop_front(), " : 0)"): hit = 1'b1;
      default: hit = 1'b0;
    endcase
    `checkh(hit, 1'b1);
    `checkh(q.size(), 1);
    `checkh(q[0], 7);
  end

  function automatic int counted_value(ref int calls, input int value);
    // verilator no_inline_task
    ++calls;
    return value;
  endfunction

  initial begin
    bit select_value;
    int calls;
    int result;
    bit [15:0] word_bits;
    string s;
    s = "ab";
    for (int i = 0; i < 2; ++i) begin
      select_value = i[0];
      calls = 0;
      word_bits = 16'hf807;
      result = $c32("(", select_value, " ? ", counted_value(calls, 32'h1234), " : ",
                    $sscanf(s, "%h", word_bits[10:3]), ")");
      `checkh(result, select_value ? 32'h1234 : 1);
      `checkh(calls, select_value ? 1 : 0);
      `checkh(word_bits, select_value ? 16'hf807 : 16'hfd5f);
      `checkh(word_bits[15:11], 5'h1f);
      `checkh(word_bits[2:0], 3'h7);
    end
  end

  initial begin
    bit hit;
    bit scan;
    bit [15:0] word_bits;
    string s;
    s = "ab";
    for (int i = 0; i < 2; ++i) begin
      scan = i[0];
      word_bits = 16'h0007;
      case (32'd1)
        $c32("(", scan, " ? ", $sscanf(s, "%h", word_bits[10:3]), " : 0)"): hit = 1'b1;
        default: hit = 1'b0;
      endcase
      `checkh(hit, scan);
      `checkh(word_bits, scan ? 16'h055f : 16'h0007);
    end
  end

  function automatic string case_label_value(string value);
    $display("label %s", value);
    return value;
  endfunction

  task automatic fork_in_loop_unique_case();
    bit [1:0] done = '0;
    for (int i = 0; i < 2; ++i) begin
      fork
        begin
          automatic string key = i[0] ? "B" : "A";
          unique case (key)
            // verilator lint_off SIDEEFFECT
            case_label_value(key): begin
              // verilator lint_on SIDEEFFECT
              #3;
              done++;
            end
          endcase
        end
        #1;
      join_any
    end
    #5;
    `checkh(done, 2'd2);

    fork
      unique case (case_label_value("P"))
        "P": #1;
        default: `stop;
      endcase
      #2;
    join
  endtask

  initial begin
    bit [1:0] done;
    done = '0;
    for (int i = 0; i < 2; ++i) begin
      fork
        begin
          automatic string key = i[0] ? "B" : "A";
          unique case (key)
            // verilator lint_off SIDEEFFECT
            case_label_value(key): begin
              // verilator lint_on SIDEEFFECT
              #3;
              done++;
            end
          endcase
        end
        #1;
      join_any
    end
    #5;
    `checkh(done, 2'd2);
    fork_in_loop_unique_case();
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
