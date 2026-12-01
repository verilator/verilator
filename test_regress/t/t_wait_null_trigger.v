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

interface ReadyIf;
  logic ready = 1'b0;
endinterface

module t;
  class Cls;
    int x = 0;
    bit flag = 0;
    event ev;

    function bit ready();
      return x == 1;
    endfunction

    function Cls self();
      return this;
    endfunction

    function bit accept_arr(int arr[2]);
      return (arr[0] + arr[1]) == 3;
    endfunction

    function bit accept_arr_ref(int arr[2], ref int cnt);
      cnt++;
      return (arr[0] + arr[1]) == 3;
    endfunction
  endclass

  int checks = 0;

  task automatic finish_if_done();
    if (checks == 26) begin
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

    function Outer self();
      return this;
    endfunction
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

  // Issue #9417: short-circuit wait on a virtual interface inside a class.
  ReadyIf rif();

  class VifWaiter;
    virtual ReadyIf vif;

    task wait_ready_or_null();
      wait (vif == null || vif.ready);
    endtask
  endclass

  VifWaiter vw_init_null;
  VifWaiter vw_become_null;
  VifWaiter vw_ready;
  bit vw_become_null_done = 0;
  bit vw_ready_done = 0;

  initial begin
    vw_init_null = new;
    vw_init_null.wait_ready_or_null();
    checks++;
    finish_if_done();
  end

  initial begin
    vw_become_null = new;
    vw_become_null.vif = rif;
    fork
      begin
        vw_become_null.wait_ready_or_null();
        vw_become_null_done = 1;
      end
      begin
        #1;
        `checkd(vw_become_null_done, 0);
        vw_become_null.vif = null;
      end
    join
    `checkd(vw_become_null_done, 1);
    checks++;
    finish_if_done();
  end

  initial begin
    vw_ready = new;
    vw_ready.vif = rif;
    fork
      begin
        vw_ready.wait_ready_or_null();
        vw_ready_done = 1;
      end
      begin
        #2;
        `checkd(vw_ready_done, 0);
        rif.ready = 1'b1;
      end
    join
    `checkd(vw_ready_done, 1);
    checks++;
    finish_if_done();
  end

  // Short-circuit ||, negated &&, ?:, ->, and chained null checks on class handles.
  Cls sc_or_null;
  Cls sc_or_clear;
  bit sc_or_clear_done = 0;

  initial begin
    wait (sc_or_null == null || sc_or_null.x == 1);
    checks++;
    finish_if_done();
  end

  initial begin
    sc_or_clear = new;
    fork
      begin
        wait (sc_or_clear == null || sc_or_clear.x == 1);
        sc_or_clear_done = 1;
      end
      begin
        #1;
        `checkd(sc_or_clear_done, 0);
        sc_or_clear = null;
      end
    join
    `checkd(sc_or_clear_done, 1);
    checks++;
    finish_if_done();
  end

  Cls sc_and;
  bit sc_and_done = 0;

  initial begin
    wait (!(sc_and != null && sc_and.x == 1));
    checks++;
    sc_and = new;
    sc_and.x = 1;
    fork
      begin
        wait (!(sc_and != null && sc_and.x == 1));
        sc_and_done = 1;
      end
      begin
        #1;
        `checkd(sc_and_done, 0);
        sc_and = null;
      end
    join
    `checkd(sc_and_done, 1);
    checks++;
    finish_if_done();
  end

  Cls sc_cond;
  bit sc_cond_done = 0;

  initial begin
    wait (sc_cond == null ? 1'b1 : sc_cond.ready());
    checks++;
    sc_cond = new;
    fork
      begin
        wait (sc_cond == null ? 1'b1 : sc_cond.ready());
        sc_cond_done = 1;
      end
      begin
        #1;
        `checkd(sc_cond_done, 0);
        sc_cond.x = 1;
      end
    join
    `checkd(sc_cond_done, 1);
    checks++;
    finish_if_done();
  end

  Cls sc_imp;

  initial begin
    wait (sc_imp != null -> sc_imp.ready());
    checks++;
    finish_if_done();
  end

  Outer sc_outer;

  initial begin
    wait (sc_outer == null || sc_outer.inner == null || sc_outer.inner.x == 1);
    sc_outer = new;
    wait (sc_outer == null || sc_outer.inner == null || sc_outer.inner.x == 1);
    checks++;
    finish_if_done();
  end

  // Dynamic simple 1-bit member wait (ET_TRUE) and re-entry after the handle becomes null.
  class SimpleWaiter;
    Cls h;
    int wakes = 0;

    task run();
      repeat (2) begin
        wait (h.flag);
        wakes++;
        if (wakes == 1) h = null;
      end
    endtask
  endclass

  SimpleWaiter sw;

  initial begin
    sw = new;
    fork
      sw.run();
      begin
        #1;
        `checkd(sw.wakes, 0);
        sw.h = new;
        sw.h.flag = 1'b1;
        #1;
        `checkd(sw.wakes, 1);
        #1;
        `checkd(sw.wakes, 1);
        sw.h = new;
        sw.h.flag = 1'b1;
      end
    join
    `checkd(sw.wakes, 2);
    checks++;
    finish_if_done();
  end

  // Conditional named event with an unselected null handle.
  Cls ev_a;
  Cls ev_b;
  bit ev_sel = 1'b1;
  bit ev_done = 0;

  initial begin
    ev_a = new;
    fork
      begin
        @(ev_sel ? ev_a.ev : ev_b.ev);
        ev_done = 1;
      end
      begin
        #1;
        `checkd(ev_done, 0);
        ->ev_a.ev;
      end
    join
    `checkd(ev_done, 1);
    checks++;
    finish_if_done();
  end

  // Method call LHS short-circuiting a null-handle RHS.
  Cls sc_lhs_call;
  Cls sc_rhs_null;

  initial begin
    sc_lhs_call = new;
    sc_lhs_call.x = 1;
    wait (sc_lhs_call.ready() || sc_rhs_null.flag);
    checks++;
    finish_if_done();
  end

  // Impure ternary selector must not be evaluated twice by the null guard.
  bit sel_q[$];
  Cls sel_a;
  Cls sel_b;

  initial begin
    sel_a = new;
    sel_b = new;
    sel_a.flag = 1'b1;
    sel_b.flag = 1'b0;
    sel_q.push_back(1'b1);
    sel_q.push_back(1'b0);
    wait (sel_q.pop_front() ? sel_a.flag : sel_b.flag);
    `checkd(sel_q.size(), 1);
    checks++;
    finish_if_done();
  end

  // Method call whose argument is lowered to an ExprStmt must still null-guard its receiver.
  Cls arr_h;
  bit arr_done = 0;

  initial begin
    fork
      begin
        wait (arr_h.accept_arr('{1, 2}));
        arr_done = 1;
      end
      begin
        #1;
        `checkd(arr_done, 0);
        arr_h = new;
      end
    join
    `checkd(arr_done, 1);
    checks++;
    finish_if_done();
  end

  // Posedge and chained member access on a method returning a handle (ExprStmt receiver).
  Cls pe_h;
  bit pe_done = 0;

  initial begin
    fork
      begin
        @(posedge pe_h.self().flag);
        pe_done = 1;
      end
      begin
        #1;
        `checkd(pe_done, 0);
        pe_h = new;
        #1;
        `checkd(pe_done, 0);
        pe_h.flag = 1'b1;
      end
    join
    `checkd(pe_done, 1);
    checks++;
    finish_if_done();
  end

  Outer ch_o;
  bit ch_done = 0;

  initial begin
    fork
      begin
        @(ch_o.self().inner.x == 5);
        ch_done = 1;
      end
      begin
        #1;
        `checkd(ch_done, 0);
        ch_o = new;
        ch_o.inner = new;
        #1;
        `checkd(ch_done, 0);
        ch_o.inner.x = 5;
      end
    join
    `checkd(ch_done, 1);
    checks++;
    finish_if_done();
  end

  // Ref argument next to an ExprStmt argument must preserve write-back to caller storage.
  Cls ref_h;
  Cls ref_other;

  initial begin
    ref_h = new;
    ref_other = new;
    wait (ref_h.accept_arr_ref('{1, 2}, ref_other.x));
    `checkd(ref_other.x, 1);
    checks++;
    finish_if_done();
  end
endmodule
