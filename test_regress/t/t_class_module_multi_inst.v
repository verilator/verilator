// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Meta Platforms, Inc. and affiliates
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// Each instance of a module declares its own classes. Each module below is instantiated with an
// 'id' of 1 and of 2. Most have one reason for their classes to differ between the instances;
// 'ref_root' and 'shared' have none.

module leaf (
    input int id
);
  int val;
  assign val = id + 10;
  function automatic int double(int n);
    return 2 * n * id;
  endfunction
endmodule

// A variable of the module
module ref_var #(
    parameter int P = 0
) (
    input int id
);
  int val;
  class Cls;
    function int get();
      return val + P;
    endfunction
  endclass
  initial begin
    automatic Cls c = new;
    val = 100 * id;
    #1;
    `checkd(c.get(), 100 * id + P);
  end
endmodule

// A task of the module which uses a variable
module ref_task (
    input int id
);
  int val;
  task automatic add(int n);
    val += n;
  endtask
  task automatic add_twice(int n);
    add(n);
    add(n);
  endtask
  class Cls;
    task run(int n);
      add_twice(n);
    endtask
  endclass
  initial begin
    automatic Cls c = new;
    c.run(id);
    #1;
    `checkd(val, 2 * id);
  end
endmodule

// A variable by its absolute name, the same in each instance
module ref_root (
    input int id
);
  class Cls;
    function int get();
      return $root.t.top_value + $root.t.top_add(1);
    endfunction
  endclass
  initial begin
    automatic Cls c = new;
    #1;
    `checkd(c.get(), 11);
  end
endmodule

// The default clocking
module ref_clocking (
    input int id
);
  bit clk;
  initial begin
    #1;
    forever #(2 * id) clk = ~clk;
  end
  default clocking cb @(posedge clk);
  endclocking
  class Cls;
    task run();
      ##3;
    endtask
  endclass
  initial begin
    automatic Cls c = new;
    c.run();
    `checkd($time, 1 + 10 * id);
  end
endmodule

// A variable of an instance below
module ref_hier (
    input int id
);
  leaf l (.id);
  class Cls;
    function int get();
      return l.val;
    endfunction
  endclass
  initial begin
    automatic Cls c = new;
    #1;
    `checkd(c.get(), id + 10);
  end
endmodule

// A function of an instance below, which only uses a port
module ref_hier_func (
    input int id
);
  for (genvar i = 0; i < 2; ++i) begin : gen
    leaf l (.id(id + i));
  end
  class Cls;
    function int get();
      return gen[1].l.double(3);
    endfunction
  endclass
  initial begin
    automatic Cls c = new;
    #1;
    `checkd(c.get(), 6 * (id + 1));
  end
endmodule

// A function of an interface connected to a port
interface func_ifc;
  int val;
  function automatic int add(int n);
    val += n;
    return val;
  endfunction
endinterface

module ref_port_func (
    func_ifc bus,
    input int id
);
  class Cls;
    function int get();
      return bus.add(id);
    endfunction
  endclass
  initial begin
    automatic Cls c = new;
    automatic int got;
    #1;
    repeat (3) got = c.get();
    `checkd(got, 3 * id);
    `checkd(bus.val, 3 * id);
  end
endmodule

// Initial values of members
module init_member (
    input int id
);
  class Inner;
    int m = id;
  endclass
  class Cls extends pkg::Base #(int);
    int m = 2 * id;
    Inner inner = new;
  endclass
  initial begin
    automatic Cls c;
    #1;
    c = new;
    `checkd(c.m, 2 * id);
    `checkd(c.inner.m, id);
  end
endmodule

// An argument for the constructor of the base class
module init_base (
    input int id
);
  class Cls extends pkg::Arg (id);
  endclass
  initial begin
    automatic Cls c;
    #1;
    c = new;
    `checkd(c.m, id);
  end
endmodule

// A class with a parameterized base calling a function and a task of the module
module param_base (
    input int id
);
  int acc;
  function automatic int scale(int n);
    return n * id;
  endfunction
  task automatic accumulate(int n);
    acc += scale(n);
  endtask
  task automatic add(int n);  // The class has an inherited method of this name
    acc = -1;
  endtask
  if (1) begin : gen
    function automatic int plus(int n);
      return n + id;
    endfunction
    class Cls extends pkg::Base #(int);
      function int get();
        return plus(10);
      endfunction
    endclass
    initial begin
      automatic Cls c = new;
      #1;
      `checkd(c.get(), 10 + id);
    end
  end
  class Cls extends pkg::Base #(int);
    function int get();
      return scale(3);
    endfunction
    task run();
      accumulate(2);
      add(4);
    endtask
  endclass
  initial begin
    automatic Cls c = new;
    #1;
    `checkd(c.get(), 3 * id);
    c.run();
    `checkd(acc, 2 * id);
    `checkd(c.total, 4 + pkg::offset);
  end
endmodule

// Static variables, of a class or a base class
module static_var (
    input int id
);
  class Base;
    static int count;
    function new();
      ++count;
    endfunction
  endclass
  class Cls extends Base;
  endclass
  initial begin
    automatic Cls c;
    repeat (id) c = new;
    #1;
    `checkd(Cls::count, id);
    `checkd(c.count, id);
  end
endmodule

// A static variable of a method
module static_local (
    input int id
);
  class Cls;
    function int calls();
      static int n;
      ++n;
      return n;
    endfunction
  endclass
  initial begin
    automatic Cls c = new;
    automatic int calls;
    repeat (id) calls = c.calls();
    `checkd(calls, id);
  end
endmodule

// A static variable of a function of the module, also called from a covergroup
module static_in_func (
    input int id
);
  function automatic int count();
    static int n;
    ++n;
    return n;
  endfunction
  covergroup cg;
    coverpoint count() {
      bins b[] = {[1 : 4]};
    }
  endgroup
  class Cls;
    function int calls();
      return count();
    endfunction
  endclass
  initial begin
    automatic Cls c = new;
    automatic int calls;
    repeat (id) calls = c.calls();
    `checkd(calls, id);
  end
endmodule

// The scope of the instance
module scope_format (
    input int id
);
  class Cls;
    function string get();
      return $sformatf("%m");
    endfunction
  endclass
  initial begin
    automatic Cls c = new;
    `checks(c.get(), $sformatf("t.i_all%0d.i_scope_format.Cls.get", id));
  end
endmodule

module scope_dpi (
    input int id
);
  import "DPI-C" context function chandle svGetScope();
  import "DPI-C" function string svGetNameFromScope(input chandle scope);
  class Cls;
    function string get();
      return svGetNameFromScope(svGetScope());
    endfunction
  endclass
  initial begin
    automatic Cls c = new;
    automatic string name = c.get();
    `checks(name.substr(0, 19), $sformatf("t.i_all%0d.i_scope_dpi", id));
  end
endmodule

// A static constraint
module static_constraint (
    input int id
);
  class Cls;
    rand int m;
    static constraint con {m > 0;}
  endclass
  initial begin
    automatic Cls c = new;
    automatic Cls d = new;
    if (id == 1) c.con.constraint_mode(0);
    #1;
    `checkd(d.con.constraint_mode(), int'(id != 1));
  end
endmodule

// Types declared in each instance, used as parameters of a class
module types (
    input bit clk,
    input int id
);
  class Cls;
    int m;
    task run();
      @(posedge clk);
      ++m;
    endtask
  endclass
  typedef struct {
    string s;
    int m;
  } struct_t;
  typedef enum {
    ZERO,
    ONE,
    TWO
  } enum_t;
  mailbox #(Cls) cls_box = new;
  mailbox #(struct_t) struct_box = new;
  mailbox #(enum_t) enum_box = new;
  initial begin
    automatic Cls c = new;
    automatic struct_t s;
    automatic enum_t e = ONE;
    c.m = id;
    cls_box.put(c);
    cls_box.get(c);
    c.run();
    `checkd(c.m, id + 1);
    s.m = id;
    struct_box.put(s);
    s.m = 0;
    struct_box.get(s);
    `checkd(s.m, id);
    enum_box.put(id == 1 ? ONE : TWO);
    enum_box.get(e);
    `checkd(int'(e), id);
  end
endmodule

package pkg;
  int offset = 5;
  function automatic int add_offset(int n);
    return n + offset;
  endfunction
  class Base #(
      type T = int
  );
    T total;
    function void add(T n);
      total += n + offset;
    endfunction
  endclass
  virtual class Item;
    pure virtual function int get_id();
  endclass
  class Arg;
    int m;
    function new(int n = 0);
      m = n;
    endfunction
  endclass
endpackage

// An interface whose instances are reached through a virtual interface
interface ifc (
    input bit clk
);
  int data;
  class Cls;
    int m;
    task run();
      @(posedge clk);
      ++m;
    endtask
  endclass
  Cls c = new;
endinterface

// A driver, which uses a port of its agent
module agent (
    ifc bus,
    input int id
);
  class Driver;
    virtual ifc vif;
    task run();
      @(posedge vif.clk);
      vif.data = id;
    endtask
  endclass
  initial begin
    automatic Driver d = new;
    d.vif = bus;
    d.run();
    `checkd(bus.data, id);
  end
endmodule

// A class derived from one all instances share
module derived (
    input int id
);
  class Cls extends pkg::Item;
    virtual function int get_id();
      return id;
    endfunction
  endclass
  Cls c = new;
endmodule

// Classes which do not refer to their instance
module shared #(
    parameter int P = 3
) (
    input int id
);
  function automatic int double(int n);
    return 2 * n;
  endfunction
  class Cls extends pkg::Base #(int);
    localparam int Q = 2;
    function int calc();
      total = P + Q + pkg::offset;
      for (int i = 0; i < m; ++i) add(pkg::add_offset(double(i)));
      return total;
    endfunction
    task delay();
      #1;
    endtask
    int m;
  endclass
  covergroup cg with function sample (int n);
    coverpoint n {
      bins b[] = {[1 : 4]};
    }
  endgroup
  initial begin
    automatic Cls c = new;
    automatic cg cov = new;
    c.m = id;
    cov.sample(id);
    c.delay();
    `checkd(c.calc(), id == 1 ? 20 : 32);
  end
endmodule

module all (
    input bit clk,
    input int id
);
  ref_var i_ref_var (.id);
  ref_task i_ref_task (.id);
  ref_root i_ref_root (.id);
  ref_clocking i_ref_clocking (.id);
  ref_hier i_ref_hier (.id);
  ref_hier_func i_ref_hier_func (.id);
  func_ifc i_func_ifc ();
  ref_port_func i_ref_port_func (
      .bus(i_func_ifc),
      .id
  );
  init_member i_init_member (.id);
  init_base i_init_base (.id);
  param_base i_param_base (.id);
  static_var i_static_var (.id);
  static_local i_static_local (.id);
  static_in_func i_static_in_func (.id);
  scope_format i_scope_format (.id);
  scope_dpi i_scope_dpi (.id);
  static_constraint i_static_constraint (.id);
  types i_types (.*);
endmodule

module t;
  int top_value = 5;
  function automatic int top_add(int n);
    return top_value + n;
  endfunction
  bit clk = 0;
  always #5 clk = ~clk;

  all i_all1 (
      .id(1),
      .*
  );
  all i_all2 (
      .id(2),
      .*
  );

  ref_var #(.P(7)) i_param1 (.id(1));
  ref_var #(.P(7)) i_param2 (.id(2));
  ref_var #(.P(8)) i_array[2] (.id(3));
  for (genvar i = 1; i < 3; ++i) begin : gen
    static_var i_static_var (.id(i));
  end

  derived i_derived1 (.id(1));
  derived i_derived2 (.id(2));
  initial begin
    automatic pkg::Item items[$];
    #1;
    items.push_back(i_derived1.c);
    items.push_back(i_derived2.c);
    `checkd(items[0].get_id(), 1);
    `checkd(items[1].get_id(), 2);
    `checkd($cast(i_derived1.c, items[0]), 1);
    `checkd($cast(i_derived1.c, items[1]), 0);  // Each instance declares its own type
  end

  shared i_shared1 (.id(1));
  shared i_shared2 (.id(2));

  ifc i_ifc1 (.*);
  ifc i_ifc2 (.*);
  agent i_agent1 (
      .bus(i_ifc1),
      .id(1)
  );
  agent i_agent2 (
      .bus(i_ifc2),
      .id(2)
  );
  virtual ifc vif;
  initial begin
    vif = i_ifc1;
    vif.c.run();
    vif = i_ifc2;
    vif.c.run();
    `checkd(i_ifc1.c.m, 1);
    `checkd(i_ifc2.c.m, 1);
  end

  initial begin
    #100;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
