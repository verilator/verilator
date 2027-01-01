// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t;

  bit did_finish;
  int after_finish;  // Statements executed after $finish
  int final_ran;

  function void mark_after();
    if (did_finish) ++after_finish;
  endfunction

  function void do_finish();
    did_finish = 1;
    $finish;
    mark_after();
  endfunction

  // Queue of jobs, finishing when work is requested but none is left
  class job;
    virtual function void check();
      mark_after();
    endfunction
  endclass

  class cls;
    job q[$];
    job j;
    virtual function void push();
      job newj;
      newj = new;
      q.push_back(newj);
    endfunction
    virtual function void work();
      if (q.size() == 0) do_finish();
      mark_after();
      j = q.pop_front();
      j.check();
    endfunction
  endclass

  function int drain(cls c, int n);
    int done;
    for (int i = 0; i < n; ++i) begin
      c.work();
      mark_after();
      ++done;
    end
    mark_after();
    return done;
  endfunction

  task automatic run(cls c);
    int total;
    total = drain(c, 5);
    mark_after();
    `checkd(total, 3);  // Not reached, as drain finishes
  endtask

  // Method overridden below a class that does not declare it
  class base;
    virtual function void fin();
    endfunction
  endclass

  class mid extends base;
  endclass

  class leaf extends mid;
    virtual function void fin();
      do_finish();
    endfunction
  endclass

  class ctor_cls;
    function new();
      do_finish();
    endfunction
  endclass

  class copy_ctor_cls;
    function new(output int result, inout int count);
      result = 7;
      count++;
      do_finish();
    endfunction
  endclass

  copy_ctor_cls obj;
  int result = 3;
  int count = 5;

  // verilator lint_off UNOPTPUBLIC
  class init_cls;
    bit z = cond_fin();
  endclass

  class plain_cls;
    int x = 5;
  endclass

  task automatic make_plain();
    /*verilator no_inline_task*/
    plain_cls o;
    o = new;
  endtask

  function int pub();
    /*verilator public*/
    do_finish();
    mark_after();
    return 1;
  endfunction
  // verilator lint_on UNOPTPUBLIC

  function bit cond_fin();
    do_finish();
    return 1;
  endfunction

  initial begin
    int scenario;
    if (!$value$plusargs("scenario=%d", scenario)) `stop;
    case (scenario)
      0: begin
        cls c;
        c = new;
        c.push();
        c.push();
        c.push();
        run(c);  // Fourth work() finishes
        mark_after();
      end
      1: begin
        base b;
        leaf l;
        l = new;
        b = l;
        b.fin();
        mark_after();
      end
      2: begin
        ctor_cls o;
        o = new;
        mark_after();
      end
      3: begin
        int r;
        r = pub();
        mark_after();
      end
      4: begin
        if (cond_fin()) mark_after();
        mark_after();
      end
      5: begin
        fork
          begin
            do_finish();
            mark_after();
          end
        join_none
        #1;
        mark_after();
      end
      6: begin
        // Finishing in an expression is legal, but cannot skip the rest of the expression
        int q[$];
        int r[$];
        q = '{1, 2};
        r = q.find(x) with (x == 1 && cond_fin());
      end
      7: begin
        // Finishing in a wait condition is legal, but cannot skip the rest of the statement
        wait (cond_fin());
      end
      8: begin
        init_cls o;
        make_plain();
        o = new;
        mark_after();
      end
      9: begin
        obj = new(result, count);
        mark_after();
      end
      default: `stop;
    endcase
  end

  function void report();
    if (!did_finish) do_finish();
  endfunction

  final begin
    report();  // Must not exit, as already finished
    ++final_ran;
    `checkd(final_ran, 1);
    `checkd(did_finish, 1);
    `checkd(after_finish, 0);
    // A constructor that finishes must not publish its handle or copy out arguments.
    `checkd(obj == null, 1'b1);
    `checkd(result, 3);
    `checkd(count, 5);
    $write("*-* All Finished *-*\n");
  end

endmodule
