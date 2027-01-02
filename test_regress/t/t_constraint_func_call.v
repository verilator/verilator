// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define check_range(gotv,minv,maxv) do if ((gotv) < (minv) || (gotv) > (maxv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d-%0d\n", `__FILE__,`__LINE__, (gotv), (minv), (maxv)); `stop; end while(0);
// verilog_format: on

class FuncConstraintTest;
  rand bit [7:0] value;
  rand bit [7:0] mask;

  function bit [7:0] get_min_value(bit [7:0] m);
    return m & 8'hF0;
  endfunction

  function bit [7:0] get_max_value(bit [7:0] m);
    return m | 8'h0F;
  endfunction

  constraint func_con {
    mask inside {[8'h10 : 8'hF0]};
    value >= get_min_value(mask);
    value <= get_max_value(mask);
  }

  function new();
  endfunction
endclass

class LocalVarFuncTest;
  rand int a;
  rand int b;
  rand int max_val;
  rand int chained_val;
  rand int init_val;
  rand int block_val;
  rand int reassigned_val;
  rand int ret_assigned_val;
  rand int compound_val;
  rand int ret_compound_val;
  rand int disable_val;
  rand int write_val;
  rand int var_begin_val;
  rand int ret_begin_val;
  rand int nested_ret_val;
  rand int member_val;
  rand int member_ref_val;
  rand int vary_arg;
  rand int vary_val;
  rand int const_limited_arg;
  rand int state_limited_arg;
  rand int arg_lhs_val;
  int state_limit;

  function int max_of(int x, int y);
    int mv;
    mv = (x > y) ? x : y;
    return mv;
  endfunction

  function int chained(int x, int y);
    int t1;
    int t2;
    t1 = x + 1;
    t2 = t1 * 2;
    return t2 + y;
  endfunction

  function int initialized(int x);
    int t = x + 1;
    return t;
  endfunction

  function int blocked(int x);
    int t;
    begin
      t = x + 1;
    end
    return t;
  endfunction

  function int reassigned(int x);
    int t;
    t = x + 1;
    t = x + 2;
    return t;
  endfunction

  function int ret_assigned(int x);
    ret_assigned = x + 1;
    ret_assigned = x + 2;
    ret_assigned = x + 3;
    return ret_assigned;
  endfunction

  function int compound_assigned(int x);
    int t;
    t = x;
    t += 2;
    return t;
  endfunction

  function int ret_compound_assigned(int x);
    ret_compound_assigned = x;
    ret_compound_assigned += 2;
    return ret_compound_assigned;
  endfunction

  function int disabled_block(int x);
    int t;
    begin : disable_blk
      t = x + 1;
      disable disable_blk;
      t = x + 100;
    end
    t = t + 2;
    return t;
  endfunction

  function int writes_statement(int x);
    int t;
    t = x + 1;
    $write("ignored");
    return t;
  endfunction

  function int var_in_begin(int x);
    begin
      int u;
      u = x + 1;
      return u;
    end
  endfunction

  function int ret_in_begin(int x);
    begin
      return x + 1;
    end
  endfunction

  function int nested_return(int x);
    begin : ret_blk
      return x;
      disable ret_blk;
    end
  endfunction

  function int member_ref(int x);
    return x + member_val;
  endfunction

  constraint local_con {
    a inside {[0 : 9]};
    b inside {[0 : 9]};
    max_of(a, b) <= max_val;
    max_val <= max_of(a, b);
    chained_val == chained(a, b);
    initialized(a) == init_val;
    block_val == blocked(a);
    reassigned_val == reassigned(a);
    ret_assigned_val == ret_assigned(a);
    compound_val == compound_assigned(a);
    ret_compound_val == ret_compound_assigned(a);
    disable_val == disabled_block(a);
    write_val == writes_statement(a);
    var_begin_val == var_in_begin(a);
    ret_begin_val == ret_in_begin(a);
    nested_ret_val == nested_return(a);
    member_val inside {[0 : 9]};
    member_ref_val == member_ref(a);
    vary_arg == 5;
    vary_val > initialized(vary_arg);
    vary_val < initialized(vary_arg) + 10;
    const_limited_arg inside {[0 : 20]};
    initialized(const_limited_arg) == 7;
    state_limited_arg inside {[0 : 20]};
    initialized(state_limited_arg) == state_limit;
    arg_lhs_val inside {[0 : 9]};
    arg_lhs_val == max_of(arg_lhs_val, b);
  }
endclass

module t;
  FuncConstraintTest fct;
  LocalVarFuncTest lvf;
  int rand_ok;
  bit [7:0] min_val;
  bit [7:0] max_val;
  int vary_val_prev;
  int vary_val_changed;

  initial begin
    fct = new();
    lvf = new();
    lvf.state_limit = 7;
    vary_val_prev = -1;
    vary_val_changed = 0;

    repeat (10) begin
      rand_ok = fct.randomize();
      `checkd(rand_ok, 1)

      `check_range(fct.mask, 8'h10, 8'hF0)

      min_val = fct.get_min_value(fct.mask);
      max_val = fct.get_max_value(fct.mask);
      `check_range(fct.value, min_val, max_val)

      rand_ok = lvf.randomize();
      `checkd(rand_ok, 1)
      `checkd(lvf.max_val, (lvf.a > lvf.b) ? lvf.a : lvf.b)
      `checkd(lvf.chained_val, (lvf.a + 1) * 2 + lvf.b)
      `checkd(lvf.init_val, lvf.a + 1)
      `checkd(lvf.block_val, lvf.a + 1)
      `checkd(lvf.reassigned_val, lvf.a + 2)
      `checkd(lvf.ret_assigned_val, lvf.a + 3)
      `checkd(lvf.compound_val, lvf.a + 2)
      `checkd(lvf.ret_compound_val, lvf.a + 2)
      `checkd(lvf.disable_val, lvf.a + 3)
      `checkd(lvf.write_val, lvf.a + 1)
      `checkd(lvf.var_begin_val, lvf.a + 1)
      `checkd(lvf.ret_begin_val, lvf.a + 1)
      `checkd(lvf.nested_ret_val, lvf.a)
      `checkd(lvf.member_ref_val, lvf.a + lvf.member_val)
      `check_range(lvf.vary_val, 7, 15)
      if (lvf.vary_val != vary_val_prev) vary_val_changed = 1;
      vary_val_prev = lvf.vary_val;
      `checkd(lvf.const_limited_arg, 6)
      `checkd(lvf.state_limited_arg, 6)
      `checkd(lvf.arg_lhs_val >= lvf.b, 1)
    end
    `checkd(vary_val_changed, 1)

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
