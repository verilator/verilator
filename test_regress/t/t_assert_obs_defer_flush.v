// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  int external_disable_count;
  int fork_isolation_count;
  int branch_disable_count;
  int nested_disable_count;
  int inner_disable_count;
  event external_disable_ready;
  event fork_queue_ready;
  event branch_disable_ready;
  event inner_disable_ready;

  sub_flush u_sub ();

  initial begin : external_disable_victim
    #1;
    assert #0 (0)
    else record_external_disable();
    ->external_disable_ready;
    #10;
  end

  initial begin
    @external_disable_ready;
    disable external_disable_victim;
  end

  initial begin
    fork
      begin
        #1;
        assert #0 (0)
        else record_fork_isolation();
        ->fork_queue_ready;
      end
      begin
        @fork_queue_ready;
      end
    join
  end

  initial begin : branch_disable_owner
    fork
      begin : branch_disable_victim
        #1;
        assert #0 (0)
        else record_branch_disable();
        ->branch_disable_ready;
        #10;
      end
    join
  end

  initial begin
    @branch_disable_ready;
    disable branch_disable_owner.branch_disable_victim;
  end

  initial begin
    @u_sub.ready;
    disable u_sub.victim;
  end

  initial begin : nested_disable_victim
    #1;
    assert #0 (0)
    else record_nested_disable();
    fork
      disable nested_disable_victim;
    join
  end

  // Disabling a scope that is not the outermost one keeps the pending report
  initial begin : inner_disable_owner
    #1;
    begin : inner_disable_victim
      assert #0 (0)
      else record_inner_disable();
      ->inner_disable_ready;
      #10;
    end
  end

  initial begin
    @inner_disable_ready;
    disable inner_disable_owner.inner_disable_victim;
  end

  // Likewise inside a block that is disabled by name from elsewhere
  int wrapped_disable_count;
  event wrapped_disable_ready;

  // Ahead of the block, so V3LinkJump handles this disable first
  initial begin
    #5;  // After the checks
    disable wrapped_disable_owner;
  end

  initial
    if ($time == 0) begin : wrapped_disable_owner
      #1;
      begin : wrapped_disable_victim
        assert #0 (0)
        else record_wrapped_disable();
        ->wrapped_disable_ready;
        #10;
      end
    end

  initial begin
    @wrapped_disable_ready;
    disable wrapped_disable_owner.wrapped_disable_victim;
  end

  // Disabling a block that is a fork branch flushes, also when the branch can disable its fork
  int jumped_disable_count;
  event jumped_disable_ready;

  initial begin : jumped_disable_owner
    fork : jumped_disable_fork
      begin : jumped_disable_victim
        #1;
        assert #0 (0)
        else record_jumped_disable();
        if ($time > 1) disable jumped_disable_fork;
        ->jumped_disable_ready;
        #10;
      end
    join
  end

  initial begin
    @jumped_disable_ready;
    disable jumped_disable_owner.jumped_disable_fork.jumped_disable_victim;
  end

  // Suspending in a called regular task flushes pending deferred assertions; returning without
  // suspending keeps them
  int task_ev_count;
  int task_ev_arg_sum;
  event task_ev;

  task wait_task_ev(input bit do_wait);
    if (do_wait) @(task_ev);
  endtask

  function void record_task_ev(input int v);
    task_ev_count++;
    task_ev_arg_sum += v;
  endfunction

  initial begin
    #1;
    assert #0 (0)
    else record_task_ev(10);
    wait_task_ev(1);
    #1;
    assert #0 (0)
    else record_task_ev(5);
    wait_task_ev(0);
  end

  initial begin
    #1;
    #0 ->task_ev;
  end

  // Suspending in an automatic task flushes pending deferred assertions
  int auto_task_ev_count;
  event auto_task_ev;

  task automatic wait_auto_task_ev;
    @(auto_task_ev);
  endtask

  function void record_auto_task_ev();
    auto_task_ev_count++;
  endfunction

  initial begin
    #1;
    assert #0 (0)
    else record_auto_task_ev();
    wait_auto_task_ev();
  end

  initial begin
    #1;
    #0 ->auto_task_ev;
  end

  // Suspending in a class task flushes the caller's pending deferred assertions
  class FlushWaiter;
    event ev;
    task wait_ev;
      @(ev);
    endtask
  endclass

  int class_task_count;
  FlushWaiter waiter = new;

  function void record_class_task();
    class_task_count++;
  endfunction

  initial begin
    #1;
    assert #0 (0)
    else record_class_task();
    waiter.wait_ev();
  end

  initial begin
    #1;
    #0 ->waiter.ev;
  end

  // Suspending in a recursive task flushes pending deferred assertions
  int rec_task_count;
  event rec_ev;

  task automatic wait_recursive_ev(input int depth);
    if (depth > 0) wait_recursive_ev(depth - 1);
    else @(rec_ev);
  endtask

  function void record_rec_task();
    rec_task_count++;
  endfunction

  initial begin
    #1;
    assert #0 (0)
    else record_rec_task();
    wait_recursive_ev(2);
  end

  initial begin
    #1;
    #0 ->rec_ev;
  end

  // Suspending in a cross-module task flushes the caller's pending assertions
  int sub_task_count;

  function void record_sub_task();
    sub_task_count++;
  endfunction

  initial begin
    #1;
    assert #0 (0)
    else record_sub_task();
    u_sub.wait_ev();
  end

  initial begin
    #1;
    #0 ->u_sub.task_ev;
  end

  // Suspending in a task called from a disable-wrapped block flushes pending deferred assertions
  int disable_task_count;
  event disable_task_ev;

  task wait_disable_task_ev;
    @(disable_task_ev);
  endtask

  initial begin : disable_task_owner
    #1;
    if ($time == 1) begin : disable_task_inner
      assert #0 (0)
      else record_disable_task();
      wait_disable_task_ev();
    end
  end

  initial begin
    #1;
    #0 ->disable_task_ev;
    #4;
    disable disable_task_owner;
  end

  function void record_disable_task();
    disable_task_count++;
  endfunction

  // Blocking intra-assignment event control flushes pending deferred assertions; non-blocking does not
  int intra_assign_count;
  int intra_assign_val;
  int intra_nba_count;
  int intra_nba_val;
  event intra_ev;
  event intra_nba_ev;

  function void record_intra_assign();
    intra_assign_count++;
  endfunction

  function void record_intra_nba();
    intra_nba_count++;
  endfunction

  initial begin
    #1;
    assert #0 (0)
    else record_intra_assign();
    intra_assign_val = @(intra_ev) 1;
  end

  initial begin
    #1;
    assert #0 (0)
    else record_intra_nba();
    intra_nba_val <= @(intra_nba_ev) 2;
  end

  initial begin
    #1;
    #0 begin
      ->intra_ev;
      ->intra_nba_ev;
    end
  end

  // Built-in std::mailbox, std::semaphore, and std::process::await do not flush deferred asserts
  mailbox #(int) mbox_get = new();
  mailbox #(int) mbox_peek = new();
  mailbox #(int) mbox_put = new(1);
  semaphore sem = new(0);
  int mbox_get_val;
  int mbox_peek_val;
  int mbox_get_count;
  int mbox_peek_count;
  int mbox_put_count;
  int sem_count;
  int proc_await_count;
  int proc_await_done;
  int proc_await_saw_done;
  process await_target;

  function void record_mbox_get();
    mbox_get_count++;
  endfunction

  function void record_mbox_peek();
    mbox_peek_count++;
  endfunction

  function void record_mbox_put();
    mbox_put_count++;
  endfunction

  function void record_sem();
    sem_count++;
  endfunction

  function void record_proc_await();
    proc_await_count++;
  endfunction

  initial begin
    #1;
    assert #0 (0)
    else record_mbox_get();
    mbox_get.get(mbox_get_val);
  end

  initial begin
    #1;
    #0 mbox_get.put(42);
  end

  initial begin
    #1;
    assert #0 (0)
    else record_mbox_peek();
    mbox_peek.peek(mbox_peek_val);
  end

  initial begin
    #1;
    #0 mbox_peek.put(7);
  end

  initial begin
    mbox_put.put(1);
    #1;
    assert #0 (0)
    else record_mbox_put();
    mbox_put.put(2);
  end

  initial begin
    int tmp;
    #1;
    #0 mbox_put.get(tmp);
  end

  initial begin
    #1;
    assert #0 (0)
    else record_sem();
    sem.get(1);
  end

  initial begin
    #1;
    #0 sem.put(1);
  end

  initial begin
    await_target = process::self();
    #1;
    #0;
    proc_await_done = 1;
  end

  initial begin
    #1;
    assert #0 (0)
    else record_proc_await();
    await_target.await();
    proc_await_saw_done = proc_await_done;
  end

  // Cycle delays (##N and ##0) are not flush points (IEEE 1800-2023 16.4.2)
  bit cycle_clk;
  int cycle_task_count;
  int cycle_zero_count;
  default clocking cb @(posedge cycle_clk);
  endclocking

  function void record_cycle_task();
    cycle_task_count++;
  endfunction

  function void record_cycle_zero();
    cycle_zero_count++;
  endfunction

  task step_cycle;
    ##1;
  endtask

  initial begin
    #1;
    assert #0 (0)
    else record_cycle_task();
    step_cycle();
  end

  initial begin
    #1;
    assert #0 (0)
    else record_cycle_zero();
    ##0;
  end

  initial begin
    #1;
    #0 cycle_clk = 1;
  end

  // Disabling a fork must still kill sibling branches containing deferred assertions
  int disabled_fork_late;
  int disabled_fork_count;
  int self_disable_late;
  int self_disable_count;

  function void record_disabled_fork();
    disabled_fork_count++;
  endfunction

  function void record_self_disable_fork();
    self_disable_count++;
  endfunction

  initial begin
    fork : workers
      begin
        disable workers;
      end
      begin
        #1;
        assert #0 (0)
        else record_disabled_fork();
        disabled_fork_late++;
      end
    join
  end

  initial begin
    fork : self_disable_workers
      forever begin
        #1;
        assert #0 (0)
        else record_self_disable_fork();
        disable self_disable_workers;
        self_disable_late++;
      end
      begin
        disable self_disable_workers;
      end
    join
  end

  // Thread 1: `line directive remapping to verilated_std.sv must still flush
  bit line_remap_wake;
  int line_remap_count;
  int line_remap_resumed;
  function void record_line_remap();
    line_remap_count++;
  endfunction

  initial begin
    #1;
    assert #0 (0)
    else record_line_remap();
// verilog_format: off
`line 70 "include/verilated_std.sv" 0
    @(posedge line_remap_wake);
`line 1000 "t/t_assert_obs_defer_flush.v" 0
// verilog_format: on
    line_remap_resumed++;
  end

  initial begin
    #1;
    #0;
    line_remap_wake = 1;
  end

  // Thread 2: Non-flushing delay-only process in a design with other flushers
  int delay_only_count;
  function void record_delay_only();
    delay_only_count++;
  endfunction

  initial begin
    repeat (3) begin
      #1;
      assert #0 (0)
      else record_delay_only();
    end
  end

  // Non-blocking delayed event trigger (->>) must not flush enclosing process
  event fire_ev_src;
  event fire_ev_dst;
  int fire_ev_count;
  function void record_fire_ev();
    fire_ev_count++;
  endfunction

  initial begin
    #1;
    assert #0 (0)
    else record_fire_ev();
    ->> @(fire_ev_src) fire_ev_dst;
  end

  initial begin
    #1;
    #0;
    ->fire_ev_src;
  end

  // Thread 3a: Fork processes in a loop must have independent pending queues
  bit fork_loop_wake;
  int fork_loop_count;
  function void record_fork_loop();
    fork_loop_count++;
  endfunction
  task automatic wait_fork_loop();
    @(posedge fork_loop_wake);
  endtask

  initial begin
    #1;
    for (int i = 0; i < 2; i++) begin
      fork
        begin
          if (i == 1) wait_fork_loop();
          if (i == 0)
            assert #0 (0)
            else record_fork_loop();
        end
        begin
          #0;
          if (i == 1) fork_loop_wake = 1;
        end
      join
    end
  end

  // Thread 3b: Per-fork-process snapshotted value queue flushing (pop_back) and
  // reactive reset of curPending across a #delay before a later event control
  bit fork_val_wake;
  bit fork_val_wake2;
  int fork_val_arg;
  int fork_val_sum;
  int fork_val_calls;
  function void record_fork_val(int v);
    fork_val_sum += v;
    fork_val_calls++;
  endfunction
  task automatic wait_fork_val();
    @(posedge fork_val_wake);
  endtask

  initial begin
    #1;
    for (int i = 0; i < 2; i++) begin
      fork_val_arg = (i == 0) ? 10 : 20;
      fork
        begin
          assert #0 (0)
          else record_fork_val(fork_val_arg);
          if (i == 1) begin
            wait_fork_val();
            fork_val_arg = 30;
            assert #0 (0)
            else record_fork_val(fork_val_arg);
            #1;
            @(posedge fork_val_wake2);
          end
        end
        begin
          #0;
          if (i == 1) begin
            fork_val_wake = 1;
            #1;
            #0;
            fork_val_wake2 = 1;
          end
        end
      join
    end
  end

  // Non-flushing fork branch (delay-only): exercises initsp without setDeferredAssertFlush
  int fork_noflush_count;
  function void record_fork_noflush();
    fork_noflush_count++;
  endfunction

  initial begin
    #1;
    fork
      begin
        assert #0 (0)
        else record_fork_noflush();
        #1;
      end
      begin
        #1;
      end
    join
  end

  // Fork branch string payload flushed on @posedge before Reactive (must not be folded by V3Life)
  bit life_flush_clk;
  string life_flush_payload = "snapshot whose size can exceed small-string optimization";
  string life_flush_got;
  int life_flush_count;
  function void record_life_flush(string s);
    life_flush_count++;
    life_flush_got = s;
  endfunction

  initial begin
    #1;
    fork
      begin
        assert #0 (0)
        else record_life_flush(life_flush_payload);
        @(posedge life_flush_clk);
      end
      #0 life_flush_clk = 1;
    join
    // Unflushed branch must still preserve the non-SSO string payload when flush is reachable
    fork
      begin
        assert #0 (0)
        else record_life_flush(life_flush_payload);
        if ($time > 100) @(posedge life_flush_clk);
      end
    join
  end

  // Suspending action task inside fork loop must not leave stale curPendingp to wrap pendingp
  event susp_action_wake;
  int susp_action_reports;
  int susp_action_sum;
  task automatic record_susp_action(int saved);
    susp_action_reports++;
    susp_action_sum += saved;
    #2;
  endtask

  initial begin
    for (int i = 1; i <= 2; i++) begin
      fork
        begin
          #1;
          assert #0 (0)
          else record_susp_action(i);
          @susp_action_wake;
        end
        begin
          #2;
          ->susp_action_wake;
        end
      join
      #3;
    end
  end

  initial begin
    #5;
    `checkd(fork_isolation_count, 1);
    `checkd(external_disable_count, 0);
    `checkd(branch_disable_count, 0);
    `checkd(u_sub.count, 0);
    `checkd(nested_disable_count, 0);
    `checkd(inner_disable_count, 1);
    `checkd(wrapped_disable_count, 1);
    `checkd(jumped_disable_count, 0);
    `checkd(task_ev_count, 1);
    `checkd(task_ev_arg_sum, 5);
    `checkd(auto_task_ev_count, 0);
    `checkd(class_task_count, 0);
    `checkd(rec_task_count, 0);
    `checkd(sub_task_count, 0);
    `checkd(disable_task_count, 0);
    `checkd(intra_assign_count, 0);
    `checkd(intra_assign_val, 1);
    `checkd(intra_nba_count, 1);
    `checkd(intra_nba_val, 2);
    `checkd(mbox_get_count, 1);
    `checkd(mbox_get_val, 42);
    `checkd(mbox_peek_count, 1);
    `checkd(mbox_peek_val, 7);
    `checkd(mbox_put_count, 1);
    `checkd(sem_count, 1);
    `checkd(proc_await_count, 1);
    `checkd(proc_await_saw_done, 1);
    `checkd(cycle_task_count, 1);
    `checkd(cycle_zero_count, 1);
    `checkd(disabled_fork_late, 0);
    `checkd(disabled_fork_count, 0);
    `checkd(self_disable_late, 0);
    `checkd(self_disable_count, 0);
    `checkd(line_remap_count, 0);
    `checkd(line_remap_resumed, 1);
    `checkd(delay_only_count, 3);
    `checkd(fire_ev_count, 1);
    `checkd(fork_loop_count, 1);
    `checkd(fork_val_calls, 2);
    `checkd(fork_val_sum, 40);
    `checkd(fork_noflush_count, 1);
    #7;
    `checkd(life_flush_count, 1);
    if (life_flush_got != life_flush_payload) `stop;
    `checkd(susp_action_reports, 2);
    `checkd(susp_action_sum, 3);
    $write("*-* All Finished *-*\n");
    $finish;
  end

  function void record_external_disable();
    external_disable_count++;
    return;
  endfunction

  function void record_fork_isolation();
    fork_isolation_count++;
    return;
  endfunction

  function void record_branch_disable();
    branch_disable_count++;
  endfunction

  function void record_nested_disable();
    nested_disable_count++;
  endfunction

  function void record_inner_disable();
    inner_disable_count++;
  endfunction

  function void record_wrapped_disable();
    wrapped_disable_count++;
  endfunction

  function void record_jumped_disable();
    jumped_disable_count++;
  endfunction
endmodule

module sub_flush;
  int count;
  event ready;
  event task_ev;

  initial begin : victim
    #1;
    assert #0 (0)
    else record();
    ->ready;
    #10;
  end

  task wait_ev;
    @(task_ev);
  endtask

  function void record();
    count++;
  endfunction
endmodule
