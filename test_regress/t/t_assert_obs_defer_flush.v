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
  int nosuspend_count;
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

  function void record_nosuspend();
    nosuspend_count++;
  endfunction

  initial begin
    #1;
    assert #0 (0)
    else record_nosuspend();
  end

  initial begin
    #3;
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
    `checkd(nosuspend_count, 1);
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
