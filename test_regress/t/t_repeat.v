// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2009 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;

  int finished = 0;  // Number of cases that ran to completion

  // Test: repeat loop statement
  reg signed [2:0] negcnt;
  integer times;
  initial begin
    times = 0;
    repeat (1) begin
      repeat (0) $stop;
      repeat (-1) $stop;
      negcnt = 'sb111;
      // Not all commercial simulators agree on the below stopping or not
      // verilator lint_off WIDTH
      repeat (negcnt) $stop;
      // verilator lint_on  WIDTH
      repeat (5) begin
        repeat (2) begin
          times = times + 1;
        end
      end
    end
    if (times != 10) $stop;
    ++finished;
  end

  // Test: repeat loop count of an unsigned value is not negative
  reg [2:0] loop_ucnt = 3'b111;
  initial begin
    automatic int loop_times = 0;
    // verilator lint_off WIDTH
    repeat (loop_ucnt) ++loop_times;
    // verilator lint_on WIDTH
    `checkd(loop_times, 7);
    ++finished;
  end

  // Test: repeat loop over an event control
  event loop_ev;
  initial begin
    repeat (3) @loop_ev;
    `checkd($time, 3);
    ++finished;
  end
  initial begin
    #1 ->loop_ev;
    #1 ->loop_ev;
    #1 ->loop_ev;
  end

  // Test: always with a repeat event control, the value is evaluated before waiting
  reg [3:0] always_val = 4'hA;
  int always_src = 1;
  event always_ev;
  always always_val = repeat (5) @always_ev 4'h5 + always_src[3:0];
  initial begin
    repeat (4) begin
      #1 ->always_ev;
    end
    #1 `checkd(always_val, 4'hA);
    always_src = 2;
    ->always_ev;
    #1 `checkd(always_val, 4'h6);
    // The always repeats, evaluating the value again
    repeat (5) begin
      #1 ->always_ev;
    end
    #1 `checkd(always_val, 4'h7);
    ++finished;
  end

  // Test: blocking assignment waits for each event, and has the value from before waiting
  bit blk_clk = 0;
  int blk_src = 11;
  int blk_dst = 0;
  initial forever #5 blk_clk = ~blk_clk;
  initial begin
    #1;
    blk_dst = repeat (3) @(posedge blk_clk) blk_src;
    `checkd($time, 25);
    `checkd(blk_dst, 11);
    ++finished;
  end
  initial begin
    #2 blk_src = 22;
    #10 `checkd(blk_dst, 0);
  end

  // Test: nonblocking assignment does not block, and updates at the last event
  bit nba_clk = 0;
  int nba_src = 33;
  int nba_dst = 0;
  initial forever #5 nba_clk = ~nba_clk;
  initial begin
    #1;
    nba_dst <= repeat (2) @(posedge nba_clk) nba_src;
    `checkd($time, 1);
    nba_src = 44;
    #13 `checkd(nba_dst, 0);
    #2 `checkd(nba_dst, 33);
    ++finished;
  end

  // Test: counts that do not wait
  event zero_ev;
  int zero_dst = 0;
  reg signed [2:0] zero_neg = 3'sb111;
  initial begin
    zero_dst = repeat (0) @zero_ev 1;
    `checkd(zero_dst, 1);
    zero_dst = repeat (-3) @zero_ev 2;
    `checkd(zero_dst, 2);
    // verilator lint_off WIDTH
    zero_dst = repeat (zero_neg) @zero_ev 3;
    // verilator lint_on WIDTH
    `checkd(zero_dst, 3);
    `checkd($time, 0);
    zero_dst <= repeat (0) @zero_ev 4;
    `checkd(zero_dst, 3);
    #1 `checkd(zero_dst, 4);
    zero_dst <= repeat (-1) @zero_ev 5;
    #1 `checkd(zero_dst, 5);
    ++finished;
  end

  // Test: count of an unsigned value is not negative
  event ucnt_ev;
  reg [2:0] ucnt = 3'b111;
  int ucnt_dst = 0;
  initial begin
    // verilator lint_off WIDTH
    ucnt_dst = repeat (ucnt) @ucnt_ev 1;
    // verilator lint_on WIDTH
    `checkd($time, 7);
    ++finished;
  end
  initial begin
    repeat (6) begin
      #1 ->ucnt_ev;
    end
    #1 `checkd(ucnt_dst, 0);
    ->ucnt_ev;
  end

  // Test: count is evaluated once, before waiting
  event once_ev;
  int once_cnt = 2;
  int once_calls = 0;
  int once_dst = 0;
  int once_nba = 0;
  function int once_count();
    ++once_calls;
    return 2;
  endfunction
  initial begin
    once_dst = repeat (once_cnt) @once_ev 1;
    `checkd($time, 2);
    `checkd(once_dst, 1);
    once_nba <= repeat (once_count()) @once_ev 2;
    once_cnt = 5;
    #10 `checkd(once_calls, 1);
    `checkd(once_nba, 0);
    #2 `checkd(once_nba, 2);
    ++finished;
  end
  initial begin
    #1 ->once_ev;
    once_cnt = 1;
    #1 ->once_ev;
    #10 ->once_ev;
    #1 ->once_ev;
  end

  // Test: count with side effects is evaluated once for a concatenation target
  event cat_ev;
  int cat_calls = 0;
  bit [3:0] cat_a = 0;
  bit [3:0] cat_b = 0;
  function int cat_count();
    ++cat_calls;
    return 2;
  endfunction
  initial begin
    {cat_a, cat_b} <= repeat (cat_count()) @cat_ev 8'h5a;
    #1 ->cat_ev;
    #1 `checkd({cat_a, cat_b}, 8'h00);
    ->cat_ev;
    #1 `checkd(cat_a, 4'h5);
    `checkd(cat_b, 4'ha);
    `checkd(cat_calls, 1);
    {cat_a, cat_b} = repeat (cat_count()) @cat_ev 8'hc3;
    `checkd(cat_calls, 2);
    `checkd({cat_a, cat_b}, 8'hc3);
    `checkd($time, 5);
    ++finished;
  end
  initial begin
    #4 ->cat_ev;
    #1 ->cat_ev;
  end

  // Test: count and events are expressions
  event expr_ev;
  int expr_a = 1;
  int expr_b = 2;
  int expr_dst = 0;
  initial begin
    expr_dst = repeat (expr_a + expr_b) @expr_ev 1;
    `checkd($time, 3);
    expr_dst = repeat (expr_a << 2) @expr_ev 2;
    `checkd($time, 7);
    ++finished;
  end
  initial begin
    repeat (7) begin
      #1 ->expr_ev;
    end
  end

  // Test: event expressions with several events and edges
  event sel_e1, sel_e2, sel_e3;
  bit sel_clk = 0;
  int sel_dst = 0;
  initial begin
    sel_dst = repeat (3) @(sel_e1 or sel_e2 or sel_e3) 1;
    `checkd($time, 3);
    sel_dst = repeat (3) @(sel_e1, sel_e2, sel_e3) 2;
    `checkd($time, 6);
    sel_dst = repeat (2) @(posedge sel_clk or sel_e1) 3;
    `checkd($time, 8);
    sel_dst = repeat (3) @(sel_clk) 4;
    `checkd($time, 11);
    sel_dst = repeat (2) @(negedge sel_clk) 5;
    `checkd($time, 15);
    `checkd(sel_dst, 5);
    ++finished;
  end
  initial begin
    #1 ->sel_e1;
    #1 ->sel_e2;
    #1 ->sel_e3;
    #1 ->sel_e1;
    #1 ->sel_e2;
    #1 ->sel_e3;
    #1 sel_clk = 1;
    #1 ->sel_e1;
    #1 sel_clk = 0;
    #1 sel_clk = 1;
    #1 sel_clk = 0;
    #1 sel_clk = 1;
    #1 sel_clk = 0;
    #1 sel_clk = 1;
    #1 sel_clk = 0;
  end

  // Test: several nonblocking assignments with event lists, each waiting for their own events
  integer multi_x = 0;
  event multi_e1, multi_e2, multi_e3;
  initial begin
    // Any of the events triggers it
    multi_x <= @(multi_e1 or multi_e2 or multi_e3) multi_x + 1;
    #1 `checkd(multi_x, 0);
    ->multi_e1;
    #1 `checkd(multi_x, 1);

    multi_x <= @(multi_e1 or multi_e2 or multi_e3) multi_x + 1;
    #1 `checkd(multi_x, 1);
    ->multi_e2;
    #1 `checkd(multi_x, 2);

    // Alternative syntax, but still the same behavior
    multi_x <= @(multi_e1, multi_e2, multi_e3) multi_x + 1;
    #1 `checkd(multi_x, 2);
    ->multi_e3;
    #1 `checkd(multi_x, 3);

    // In combination with repeat
    multi_x <= repeat (3) @(multi_e1, multi_e2, multi_e3) multi_x + 1;
    #1 `checkd(multi_x, 3);
    ->multi_e1;
    #1 `checkd(multi_x, 3);
    ->multi_e2;
    #1 `checkd(multi_x, 3);
    ->multi_e3;
    #1 `checkd(multi_x, 4);
    ++finished;
  end

  // Test: in a task, with different counts running at once
  event task_ev;
  int task_dst[3];
  task automatic task_set(input int idx, input int cnt, input int val);
    task_dst[idx] <= repeat (cnt) @task_ev val;
  endtask
  task automatic task_wait(input int cnt, output int val);
    val = repeat (cnt) @task_ev 7;
  endtask
  int task_val = 0;
  initial begin
    task_set(0, 1, 10);
    task_set(1, 2, 20);
    task_set(2, 3, 30);
    #1 ->task_ev;
    #1 `checkd(task_dst[0], 10);
    `checkd(task_dst[1], 0);
    ->task_ev;
    #1 `checkd(task_dst[1], 20);
    `checkd(task_dst[2], 0);
    ->task_ev;
    #1 `checkd(task_dst[2], 30);
    #1 ->task_ev;
    #1 ->task_ev;
    #1 `checkd(task_val, 7);
    ++finished;
  end
  initial begin
    #4 task_wait(2, task_val);
    `checkd($time, 6);
    `checkd(task_val, 7);
    ++finished;
  end

  // Test: nonblocking target indices are evaluated before waiting
  event idx_ev;
  int idx_dst[3];
  int idx_i = 1;
  initial begin
    idx_dst[idx_i] <= repeat (2) @idx_ev 5;
    idx_i = 2;
    #1 ->idx_ev;
    #1 ->idx_ev;
    #1 `checkd(idx_dst[0], 0);
    `checkd(idx_dst[1], 5);
    `checkd(idx_dst[2], 0);
    ++finished;
  end

  // Test: in a loop, each repeat event control is evaluated again
  event loop_nba_ev;
  int loop_nba_dst[3];
  int loop_nba_i;
  initial begin
    for (loop_nba_i = 0; loop_nba_i < 3; ++loop_nba_i) begin
      loop_nba_dst[loop_nba_i] <= repeat (loop_nba_i + 1) @loop_nba_ev loop_nba_i + 100;
    end
    #1 ->loop_nba_ev;
    #1 ->loop_nba_ev;
    #1 ->loop_nba_ev;
    #1 `checkd(loop_nba_dst[0], 100);
    `checkd(loop_nba_dst[1], 101);
    `checkd(loop_nba_dst[2], 102);
    ++finished;
  end

  initial begin
    #100;
    `checkd(finished, 17);
    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
