// DESCRIPTION: Verilator: wait trigger evaluation through null references
/*
 * This file ONLY is placed under the Creative Commons Public Domain.
 * SPDX-FileCopyrightText: 2026 Xia Chao
 * SPDX-License-Identifier: CC0-1.0
 */

// A wait on a null class or fork dynamic-scope member must not fault.

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

interface bus_if;
  bit ready = 0;
endinterface

module t;
  class Cls;
    int x = 0;

    function bit ready();
      return x == 1;
    endfunction

    function Cls self();
      return this;
    endfunction
  endclass

  int checks = 0;

  task automatic finish_if_done();
    if (checks == 18) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  endtask

  Cls c;

  // Wait on a class member before the handle is assigned.
  initial begin
    wait (c != null);
    wait (c.x == 1);
    `checkd(c.x, 1);
    checks++;
    finish_if_done();
  end

  initial begin
    c = new;
    c.x = 1;
  end

  // A method call through a null handle must not fault.
  Cls e;

  initial begin
    wait (e.ready());
    checks++;
    finish_if_done();
  end

  // A method returning a class can form another nullable base.
  initial begin
    wait (e.self().x == 1);
    checks++;
    finish_if_done();
  end

  initial begin
    #1 e = new;
    #1 e.x = 1;
  end

  // Two independent null handles in one wait.
  Cls d;

  initial begin
    wait (c != null);
    wait (d != null);
    wait (c.x == d.x);
    checks++;
    finish_if_done();
  end

  initial begin
    d = new;
    d.x = 1;
  end

  class Outer;
    Cls inner;
  endclass

  // A wait through a nested null class chain must not fault.
  Outer o;

  initial begin
    wait (o != null);
    wait (o.inner != null);
    wait (o.inner.x == 2);
    checks++;
    finish_if_done();
  end

  initial begin
    o = new;
    o.inner = new;
    o.inner.x = 2;
  end

  int flag = 0;
  bit dyn_done = 0;

  // Wait on an automatic task local inside a deferred fork branch.
  task automatic dyn_wait();
    automatic int id = 1;
    fork
      begin
        wait (flag == id);
        dyn_done = 1;
      end
    join_none
    wait fork;
  endtask

  initial begin
    flag = 1;
    dyn_wait();
    `checkd(dyn_done, 1);
    checks++;
    finish_if_done();
  end

  bit enabled = 0;

  // A fork that is never entered must not fault.
  task automatic unreached();
    if (!enabled) return;
    fork
      wait (c.x == 2);
    join
  endtask

  initial begin
    unreached();
    checks++;
    finish_if_done();
  end

  // Both an initially null interface and a later disconnection satisfy the wait.
  class Driver;
    virtual bus_if vif;
    bit done = 0;

    task wait_ready_or_unplugged();
      wait (vif == null || vif.ready);
      done = 1;
    endtask
  endclass

  bus_if bus ();
  initial begin
    Driver init_null;
    Driver become_null;
    init_null = new;
    become_null = new;
    become_null.vif = bus;
    fork
      init_null.wait_ready_or_unplugged();
      become_null.wait_ready_or_unplugged();
    join_none
    #1;
    `checkd(init_null.done, 1);
    `checkd(become_null.done, 0);
    #1 become_null.vif = null;
    #1;
    `checkd(become_null.done, 1);
    checks++;
    finish_if_done();
  end

  // Short circuiting also applies under negation and through nested handles.
  initial begin
    Outer outer;
    outer = new;
    wait (outer == null || outer.inner == null || outer.inner.x == 3);
    wait (!(outer.inner != null && outer.inner.x == 3));
    wait ((outer.inner != null) -> outer.inner.ready());
    checks++;
    finish_if_done();
  end

  // A conditional skips the unselected method call, then waits on a live object.
  Cls conditional_handle;
  initial begin
    wait (conditional_handle == null ? 1'b1 : conditional_handle.ready());
    conditional_handle = new;
    wait (conditional_handle == null ? 1'b1 : conditional_handle.ready());
    `checkd(conditional_handle.x, 1);
    conditional_handle.x = 2;
    wait (conditional_handle == null || (conditional_handle.x != 0));
    checks++;
    finish_if_done();
  end
  initial begin
    #2 conditional_handle.x = 1;
  end

  // A wait on a member stays suspended while the handle is null.
  class MemberWaiter;
    Driver drv;

    task run();
      wait (!(drv != null && drv.done));
      wait (drv.done);
      `checkd(drv.done, 1);
    endtask
  endclass

  MemberWaiter member_waiter = new;
  initial begin
    member_waiter.run();
    checks++;
    finish_if_done();
  end
  initial begin
    #1 member_waiter.drv = new;
    #1 member_waiter.drv.done = 1;
  end

  int calls = 0;
  function bit bypass();
    calls++;
    return 1;
  endfunction

  // A side-effecting left operand still short circuits the null right operand.
  Cls skipped_handle;
  initial begin
    wait (bypass() || skipped_handle.ready());
    `checkd(calls > 0, 1);
    checks++;
    finish_if_done();
  end

  // Only the selected conditional branch is evaluated.
  class SelectWaiter;
    Cls handle;
    bit select_member = 0;

    task run();
      wait (select_member ? handle.x == 1 : 1'b1);
      select_member = 1;
      wait (select_member ? handle.x == 1 : 1'b1);
      `checkd(handle.x, 1);
    endtask
  endclass

  SelectWaiter select_waiter = new;
  initial begin
    select_waiter.run();
    checks++;
    finish_if_done();
  end
  initial begin
    #2 select_waiter.handle = new;
    #1 select_waiter.handle.x = 1;
  end

  // A nested handle can become non-null after the wait has started.
  class NestedWaiter;
    Outer nested;

    task run();
      wait (nested.inner.x == 2);
      `checkd(nested.inner.x, 2);
    endtask
  endclass

  NestedWaiter nested_waiter = new;
  initial begin
    nested_waiter.run();
    checks++;
    finish_if_done();
  end
  initial begin
    #1 nested_waiter.nested = new;
    #1 nested_waiter.nested.inner = new;
    #1 nested_waiter.nested.inner.x = 2;
  end

  function automatic bit mark(ref int value);
    value = 1;
    return 1;
  endfunction

  // A selected function call retains the original ref argument's storage.
  initial begin
    Cls reference_handle;
    wait (reference_handle == null || mark(reference_handle.x));
    reference_handle = new;
    wait (reference_handle == null || mark(reference_handle.x));
    `checkd(reference_handle.x, 1);
    checks++;
    finish_if_done();
  end

  class TakingHolder;
    Cls value;

    function Cls take();
      Cls result = value;
      value = null;
      return result;
    endfunction

    task run();
      wait (take().x == 1);
    endtask
  endclass

  // The handle expression is evaluated once per evaluation of the wait condition.
  initial begin
    TakingHolder holder;
    holder = new;
    holder.value = new;
    holder.value.x = 1;
    holder.run();
    `checkd(holder.value == null, 1);
    checks++;
    finish_if_done();
  end

  // A wait on a built-in RNG method stays suspended while the handle is null.
  class RandStateWaiter;
    Cls h;
    Cls h_or;
    bit dir_done = 1'b0;
    bit or_done = 1'b0;

    task wait_dir();
      wait (h.get_randstate() != "");
      dir_done = 1'b1;
    endtask

    task wait_or();
      wait (h_or == null || h_or.get_randstate() != "");
      or_done = 1'b1;
    endtask
  endclass

  initial begin
    automatic RandStateWaiter rsw = new();
    fork
      rsw.wait_dir();
      rsw.wait_or();
    join_none
    #1;
    `checkd(rsw.dir_done, 1'b0);
    `checkd(rsw.or_done, 1'b1);
    rsw.h = new();
    #1;
    `checkd(rsw.dir_done, 1'b1);
    checks++;
    finish_if_done();
  end

  // A wait with a ref argument through a null container element must not insert missing entries.
  Cls lval_map[int];
  Cls lval_q[$];
  Cls lval_arr[2];
  Cls lval_dyn[];
  bit lval_map_done = 1'b0;
  bit lval_q_done = 1'b0;
  bit lval_arr_done = 1'b0;
  bit lval_dyn_done = 1'b0;

  initial begin
    lval_dyn = new[1];
    fork
      begin
        wait (mark(lval_map[7].x));
        lval_map_done = 1'b1;
      end
      begin
        wait (mark(lval_q[0].x));
        lval_q_done = 1'b1;
      end
      begin
        wait (mark(lval_arr[0].x));
        lval_arr_done = 1'b1;
      end
      begin
        wait (mark(lval_dyn[0].x));
        lval_dyn_done = 1'b1;
      end
    join_none

    #1;
    `checkd(lval_map.exists(7), 0);
    `checkd(lval_q.size(), 0);
    `checkd(lval_map_done, 1'b0);
    `checkd(lval_q_done, 1'b0);
    `checkd(lval_arr_done, 1'b0);
    `checkd(lval_dyn_done, 1'b0);

    begin
      automatic Cls m_h = new();
      automatic Cls q_h = new();
      automatic Cls a_h = new();
      automatic Cls d_h = new();
      lval_map[7] = m_h;
      lval_q.push_back(q_h);
      lval_arr[0] = a_h;
      lval_dyn[0] = d_h;
    end
    #1;
    `checkd(lval_map_done, 1'b1);
    `checkd(lval_q_done, 1'b1);
    `checkd(lval_arr_done, 1'b1);
    `checkd(lval_dyn_done, 1'b1);
    `checkd(lval_map[7].x, 1);
    `checkd(lval_q[0].x, 1);
    `checkd(lval_arr[0].x, 1);
    `checkd(lval_dyn[0].x, 1);
    checks++;
    finish_if_done();
  end
endmodule
