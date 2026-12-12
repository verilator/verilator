// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// Each attempt failing on the same tick runs the fail action once (IEEE 1800-2023 16.14.1).
class Reporter;
  virtual task report(ref int count);
  endtask
endclass

class SlowReporter extends Reporter;
  virtual task report(ref int count);
    #3;
    count++;
  endtask
endclass

module t;
  bit clk;
  bit b = 1;

  always #2 clk = !clk;

  // The fail action of a labeled assertion declares a variable.
  int n;
  lab :
  assert property (@(posedge clk) b [* 2])
  else for (int i = 0; i < 1; ++i) n++;

  // A nonblocking fail action reads the value from before the time step for every attempt.
  int n_nba;
  assert property (@(posedge clk) b [* 2])
  else n_nba <= n_nba + 1;

  // Delayed fail actions start in the time step of their failure, and do not
  // hide the failure on the next tick.
  time fail_times[$];
  assert property (@(posedge clk) b [* 2])
  else begin
    #3;
    fail_times.push_back($time);
  end

  // Delayed fail actions of the same tick do not wait for each other.
  time fail3_times[$];
  assert property (@(posedge clk) b [* 3])
  else begin
    #3;
    fail3_times.push_back($time);
  end

  // The delay is in an override of the called task.
  int n_virtual;
  SlowReporter slow = new;
  Reporter reporter = slow;
  assert property (@(posedge clk) b [* 2])
  else reporter.report(n_virtual);

  // A delayed fail action is a named block declaring a variable.
  int n_block;
  assert property (@(posedge clk) b [* 2])
  else begin : blk
    int unused;
    #1;
    n_block++;
  end

  // A fail action outlasting the clock period does not hide later failures.
  int n_long;
  assert property (@(posedge clk) b [* 2])
  else begin
    #9;
    n_long++;
  end

  // The pass action calls a task that waits, and the attempts ending on a tick both pass and fail.
  int n_pass, n_pass_fail;
  task count_pass;
    #1;
    n_pass++;
  endtask
  assert property (@(posedge clk) b [* 2]) count_pass();
  else n_pass_fail++;

  // The fail actions of a tick each run as their own process.
  int n_process, n_shared;
  process process_last;
  time process_time;
  assert property (@(posedge clk) b [* 3])
  else begin
    if (process_time == $time && process_last == process::self()) n_shared++;
    process_last = process::self();
    process_time = $time;
    n_process++;
  end

  initial begin
    // Two attempts fail at time 10, and one at time 14.
    @(negedge clk);
    @(negedge clk);
    b = 0;
    @(negedge clk);
    @(negedge clk);
    b = 1;
    repeat (4) @(negedge clk);
    `checkd(n, 3);
    `checkd(n_nba, 2);
    `checkd(fail_times.size(), 3);
    `checkd(fail_times[0], 13);
    `checkd(fail_times[1], 13);
    `checkd(fail_times[2], 17);
    `checkd(fail3_times.size(), 4);
    `checkd(fail3_times[0], 13);
    `checkd(fail3_times[1], 13);
    `checkd(fail3_times[2], 13);
    `checkd(fail3_times[3], 17);
    `checkd(n_virtual, 3);
    `checkd(n_block, 3);
    `checkd(n_long, 3);
    `checkd(n_pass, 4);
    `checkd(n_pass_fail, 3);
    `checkd(n_process, 4);
    `checkd(n_shared, 0);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
