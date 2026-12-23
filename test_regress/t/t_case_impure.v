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

  function automatic int step(ref int trace, input int digit, input int value);
    trace = 10 * trace + digit;
    return value;
  endfunction

  function automatic int scan_local_label(int select, string s, output int trace);
    // verilator no_inline_task
    int value;
    trace = 0;
    value = 17;
    case (step(trace, 1, select))
      step(trace, 2, 0), step(trace, 3, $sscanf(s, "%d", value)): return value;
      step(trace, 4, 2), step(trace, 5, 2 + $sscanf(s, "%h", value)): return value + 100;
      default: return -1;
    endcase
  endfunction

  function automatic logic [15:0] decode_locals(logic [2:0] select);
    // verilator no_inline_task
    logic [6:0] low;
    logic [8:0] high;
    case (select)
      3'd0: begin low = 7'd11; high = 9'd101; end
      3'd2: begin low = 7'd22; high = 9'd202; end
      3'd5: begin low = 7'd55; high = 9'd505; end
      default: begin low = 7'd77; high = 9'd407; end
    endcase
    return {high, low};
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
    logic [15:0] decoded;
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
    begin
      int trace;
      localparam int expected_trace[5] = '{12, 123, 1234, 12345, 12345};
      localparam int expected_hit[5] = '{17, 23, 123, 135, -1};
      foreach (expected_trace[i]) begin
        #1;
        hit = scan_local_label(int'($time) - 1, "23", trace);
        `checkd(trace, expected_trace[i]);
        `checkd(hit, expected_hit[i]);
      end
    end
    decoded = decode_locals(3'd2);
    `checkd(decoded[6:0], 22);
    `checkd(decoded[15:7], 202);
    decoded = decode_locals(3'd7);
    `checkd(decoded[6:0], 77);
    `checkd(decoded[15:7], 407);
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
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
