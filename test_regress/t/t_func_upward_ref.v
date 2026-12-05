// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

// 'invoke' in interface 'simple_if' calls the task of 'simple_parent
interface simple_if;
  task automatic invoke();
    increment();
  endtask
endinterface

module simple_parent;
  int result = 0;
  simple_if intf();

  task automatic increment();
    result++;
  endtask
endmodule

// 'update()' in interface 'update' calls the task of 'task_parent' or the function of
// 'function_parent', whichever module holds the interface.
interface update;
  task automatic invoke();
    update();
  endtask
endinterface

module update_consumer(update bus);
  task automatic invoke();
    bus.invoke();
  endtask
endmodule

module update_forwarder(update bus);
  update_consumer consumer(.bus(bus));

  task automatic invoke();
    consumer.invoke();
  endtask
endmodule

module task_parent;
  int result = 1;
  update bus();
  update_forwarder forwarder(.bus(bus));

  task automatic update();
    result = result * 2;
  endtask
endmodule

module function_parent;
  int result = 0;
  update bus();
  update_forwarder forwarder(.bus(bus));

  function void update();
    result++;
  endfunction
endmodule

// 'param_value()' in 'param_getter' calls the function of the 'param_branch' holding it,
// so its width follows that instance's W parameter.
interface param_getter;
  function automatic int width();
    return $bits(param_value());
  endfunction
endinterface

module param_branch #(parameter int W = 8);
  param_getter g();

  function automatic logic [W-1:0] param_value();
    return '0;
  endfunction
endmodule

// 'pruned_value()' in each 'pruned_leaf' calls the function of the 'pruned_good' holding it.
// The instance in the generate block that is removed needs no definition.
module pruned_leaf;
  function automatic int value();
    return int'(pruned_value());
  endfunction

  function automatic int width();
    return $bits(pruned_value());
  endfunction
endmodule

module pruned_good #(parameter int W = 8);
  function automatic logic [W-1:0] pruned_value();
    return 1;
  endfunction
  pruned_leaf x();
endmodule

module pruned_parent;
  pruned_good #(8) narrow();
  pruned_good #(16) wide();
  if (0) begin : gone
    pruned_leaf x();
  end
endmodule

// Function/task calls in 'const_deep_child', its class included,
// use the nearest declaration above each instance: 'get_value'
// from 'const_deep_parent' for m.c, and from block 'blk' for blk.m.c.
module const_deep_child;
  class Value;
    function automatic int read();
      return get_amount() + int'(get_value());
    endfunction

    function automatic int width();
      return $bits(get_value());
    endfunction
  endclass

  function automatic int read();
    Value value = new;
    return value.read();
  endfunction

  function automatic int width();
    Value value = new;
    return value.width();
  endfunction
endmodule

module const_deep_mid;
  const_deep_child c();
endmodule

module const_deep_parent;
  function automatic int get_amount();
    return 100;
  endfunction

  function automatic logic [7:0] get_value();
    return 8'd7;
  endfunction

  const_deep_mid m();

  begin : blk
    function automatic logic [15:0] get_value();
      return 16'd19;
    endfunction
    const_deep_mid m();
  end
endmodule

// 'upward_pkg_value()' calls the function re-exported by 'upward_pkg_b',
// unless an explicit import of 'upward_pkg_explicit' in the enclosing block hides it.
package upward_pkg_a;
  function automatic logic [11:0] upward_pkg_value();
    return '0;
  endfunction
endpackage

package upward_pkg_b;
  import upward_pkg_a::*;
  export upward_pkg_a::*;
endpackage

package upward_pkg_explicit;
  function automatic logic [19:0] upward_pkg_value();
    return '0;
  endfunction
endpackage

module const_import_child;
  function automatic int width();
    return $bits(upward_pkg_value());
  endfunction
endmodule

module const_import_parent;
  import upward_pkg_b::*;
  const_import_child c();
  begin : with_explicit_import
    import upward_pkg_b::*;
    import upward_pkg_explicit::upward_pkg_value;
    const_import_child c();
  end
endmodule

// Resolve to builtin 'srandom()', not the function of 'builtin_parent'
module builtin_leaf;
  class C;
    function void check();
      srandom(1);
    endfunction
  endclass

  function automatic void check();
    C c = new;
    c.check();
  endfunction
endmodule

module builtin_parent;
  function automatic void srandom(int seed);
    $stop;
  endfunction
  builtin_leaf l();
endmodule

// 'gen_value()' in each 'gen_leaf' calls the function of its own loop iteration
module gen_leaf;
  function automatic int value();
    return gen_value();
  endfunction
endmodule

module gen_parent;
  for (genvar i = 1; i <= 2; i++) begin : g
    function automatic int gen_value();
      return i;
    endfunction
    gen_leaf l();
  end
endmodule

// 't.top_value' in 'top_ref_leaf' names the top module, found above all instances
module top_ref_leaf;
  function automatic int value();
    return t.top_value;
  endfunction
endmodule

module top_ref_mid;
  top_ref_leaf l();
endmodule

module t;
  builtin_parent builtin();
  simple_parent simple_parent();
  task_parent task_instance();
  function_parent function_instance();
  param_branch #(8) param_default();
  param_branch #(16) param_override();
  pruned_parent pruned();
  const_deep_parent const_deep();
  const_import_parent const_import();
  gen_parent gen();
  int top_value = 4;
  top_ref_mid top_ref();

  initial begin
    simple_parent.intf.invoke();
    task_instance.forwarder.invoke();
    function_instance.forwarder.invoke();
    `checkd(simple_parent.result, 1);
    `checkd(task_instance.result, 2);
    `checkd(function_instance.result, 1);

    `checkd(param_default.g.width(), 8);
    `checkd(param_override.g.width(), 16);

    `checkd(pruned.narrow.x.value(), 1);
    `checkd(pruned.narrow.x.width(), 8);
    `checkd(pruned.wide.x.width(), 16);

    `checkd(const_deep.m.c.width(), 8);
    `checkd(const_deep.m.c.read(), 107);
    `checkd(const_deep.blk.m.c.width(), 16);
    `checkd(const_deep.blk.m.c.read(), 119);

    `checkd(const_import.c.width(), 12);
    `checkd(const_import.with_explicit_import.c.width(), 20);

    builtin.l.check();

    `checkd(gen.g[1].l.value(), 1);
    `checkd(gen.g[2].l.value(), 2);
    `checkd(top_ref.l.value(), 4);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
