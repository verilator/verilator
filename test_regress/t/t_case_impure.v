// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  int cnt;

  function automatic int count(int v);
    ++cnt;
    return v;
  endfunction

  // Items are evaluated in order, each at most once, until the first match
  function automatic int pick(int x);
    case (x)
      count(1): return 10;
      count(2), count(3): return 20;
      default: return 30;
    endcase
  endfunction

  function automatic bit match_item(input bit [2:0] s, input bit p, r, input bit [1:0] a, b,
                                    input bit tail);
    // verilator no_inline_task
    case (s)
      {((p ^ r) ? a : b), tail}: return 1'b1;
      default: return 1'b0;
    endcase
  endfunction

  task automatic match_item_task(input bit [2:0] s, input bit p, r, input bit [1:0] a, b,
                                 input bit tail, output bit match);
    // verilator no_inline_task
    case (s)
      {((p ^ r) ? a : b), tail}, 3'b000: match = 1'b1;
      default: match = 1'b0;
    endcase
  endtask

  function automatic bit match_wild_item(input bit [2:0] s, input bit take, p, r,
                                         input bit [1:0] other, input bit tail);
    // verilator no_inline_task
    casez (s)
      // verilator lint_off CASEWITHX
      {(take ? ((p ^ r) ? 2'bx1 : 2'b?0) : other), tail}: return 1'b1;
      // verilator lint_on CASEWITHX
      default: return 1'b0;
    endcase
  endfunction

  class Cls;
    int m;
    function new(int m);
      this.m = m;
    endfunction
  endclass

  typedef struct {int m;} s_t;

  initial begin
    int hit;
    cnt = 0;
    `checkd(pick(1), 10);
    `checkd(cnt, 1);
    cnt = 0;
    `checkd(pick(2), 20);
    `checkd(cnt, 2);
    cnt = 0;
    `checkd(pick(3), 20);
    `checkd(cnt, 3);
    cnt = 0;
    `checkd(pick(4), 30);
    `checkd(cnt, 3);
    // The case expression is evaluated once
    cnt = 0;
    case (count(2))
      count(1): hit = 1;
      count(2): hit = 2;
      default: hit = 3;
    endcase
    `checkd(hit, 2);
    `checkd(cnt, 3);
    // A member select of an impure case expression is also evaluated once
    begin
      Cls cq[$];
      s_t sq[$];
      Cls c;
      c = new(2);
      cq.push_back(c);
      c = new(5);
      cq.push_back(c);
      case (cq.pop_front().m)
        1: hit = 1;
        2: hit = 2;
        default: hit = 3;
      endcase
      `checkd(hit, 2);
      `checkd(cq.size(), 1);
      sq.push_back('{m: 2});
      sq.push_back('{m: 5});
      case (sq.pop_front().m)
        1: hit = 1;
        2: hit = 2;
        default: hit = 3;
      endcase
      `checkd(hit, 2);
      `checkd(sq.size(), 1);
    end
    begin
      bit [3:0] function_matches;
      bit [3:0] task_matches;
      bit [7:0] wild_matches;
      bit match;
      for (int i = 0; i < 4; ++i) begin
        function_matches[i] = match_item(3'b101, i[1], i[0], 2'b10, 2'b01, 1'b1);
        match_item_task(3'b101, i[1], i[0], 2'b10, 2'b01, 1'b1, match);
        task_matches[i] = match;
      end
      `checkd(function_matches, 4'b0110);
      `checkd(task_matches, 4'b0110);
      for (int i = 0; i < 8; ++i) begin
        wild_matches[7 - i] = match_wild_item(3'b101, i[2], i[1], i[0], 2'b01, 1'b1);
      end
      `checkd(wild_matches, 8'b0000_1001);
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
