// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// Test: pre/post_randomize callbacks on nested rand class objects and inherited methods
// Covers: IEEE 1800-2023 18.4.1 recursive callback invocation

// --- Inherited callbacks (no override) ---

class BaseInherit;
  rand int x;
  int pre_count;
  int post_count;

  function new();
    pre_count = 0;
    post_count = 0;
  endfunction

  function void pre_randomize;
    pre_count++;
  endfunction

  function void post_randomize;
    post_count++;
  endfunction
endclass

class DerivedNoOverride extends BaseInherit;
  rand int y;

  function new();
    super.new();
  endfunction
  // Does NOT override pre/post_randomize
endclass

class DerivedPartialOverride extends BaseInherit;
  rand int z;
  int derived_pre_count;

  function new();
    super.new();
    derived_pre_count = 0;
  endfunction

  function void pre_randomize;
    derived_pre_count++;
    super.pre_randomize();
  endfunction
  // Does NOT override post_randomize
endclass

// Override both without calling super
class DerivedOverrideBoth extends BaseInherit;
  rand int w;
  int derived_pre_count;
  int derived_post_count;

  function new();
    super.new();
    derived_pre_count = 0;
    derived_post_count = 0;
  endfunction

  function void pre_randomize;
    derived_pre_count++;
  endfunction

  function void post_randomize;
    derived_post_count++;
  endfunction
endclass

// Override only post_randomize without calling super
class DerivedOverridePostOnly extends BaseInherit;
  rand int v;
  int derived_post_count;

  function new();
    super.new();
    derived_post_count = 0;
  endfunction

  // Does NOT override pre_randomize -> should inherit BaseInherit's
  function void post_randomize;
    derived_post_count++;
  endfunction
endclass

// --- Nested rand class callbacks (3-level) ---

class Level3;
  rand bit [7:0] val;
  int pre_count;
  int post_count;

  constraint c_val {val inside {[10 : 200]};}

  function new();
    pre_count = 0;
    post_count = 0;
  endfunction

  function void pre_randomize;
    pre_count++;
  endfunction

  function void post_randomize;
    post_count++;
  endfunction
endclass

class Level2;
  rand Level3 l3;
  rand bit [7:0] val;
  int pre_count;
  int post_count;

  constraint c_val {val inside {[1 : 100]};}

  function new();
    l3 = new();
    pre_count = 0;
    post_count = 0;
  endfunction

  function void pre_randomize;
    pre_count++;
  endfunction

  function void post_randomize;
    post_count++;
  endfunction
endclass

class Level1;
  rand Level2 l2;
  rand bit [7:0] val;
  int pre_count;
  int post_count;

  constraint c_val {val inside {[50 : 150]};}

  function new();
    l2 = new();
    pre_count = 0;
    post_count = 0;
  endfunction

  function void pre_randomize;
    pre_count++;
  endfunction

  function void post_randomize;
    post_count++;
  endfunction
endclass

// --- Cycles of rand class handles (#9063) ---

typedef class CycB;

class CycA;
  rand CycB b;
  int pre_count;
  function void pre_randomize;
    pre_count++;
  endfunction
endclass

class CycB;
  rand CycA a;
  int pre_count;
  function void pre_randomize;
    pre_count++;
  endfunction
endclass

typedef class CycDerivedA;

class CycBase;
  rand CycDerivedA a;
endclass

class CycDerived extends CycBase;
endclass

class CycDerivedA;
  rand CycDerived b;
endclass

// --- Cycles through rand containers and unpacked structs (#9123) ---

class CycNodeDyn;
  rand bit [7:0] x;
  rand CycNodeDyn kids[];
endclass

class CycNodeFix;
  rand bit [7:0] x;
  rand CycNodeFix kids[2];
endclass

class CycNodeQ;
  rand bit [7:0] x;
  rand CycNodeQ kids[$];
endclass

class CycNodeAssoc;
  rand bit [7:0] x;
  rand CycNodeAssoc kids[int];
endclass

typedef class CycNodeTd;
typedef CycNodeTd cyc_node_td_arr_t[];

class CycNodeTd;
  rand bit [7:0] x;
  rand cyc_node_td_arr_t kids;
endclass

class CycNode2D;
  rand bit [7:0] x;
  rand CycNode2D kids[1][1];
endclass

typedef class CycArrB;

class CycArrA;
  rand bit [7:0] x;
  rand CycArrB b[];
endclass

class CycArrB;
  rand bit [7:0] y;
  rand CycArrA a;
endclass

typedef class CycArrRevA;

class CycArrRevB;
  rand bit [7:0] y;
  rand CycArrRevA a;
endclass

class CycArrRevA;
  rand bit [7:0] x;
  rand CycArrRevB b[];
endclass

typedef class CycStructNode;

typedef struct {
  int ignored_tag;
  rand bit [7:0] s_val;
  rand CycStructNode child;
} cyc_link_s;

class CycStructNode;
  rand bit [7:0] x;
  rand cyc_link_s link;
endclass

class Arr2DLeaf;
  rand bit [7:0] x;
endclass

class Arr2DHolder;
  rand Arr2DLeaf kids[1][1];
endclass

class StructLeaf;
  rand bit [7:0] x;
endclass

typedef struct {
  int tag;
  rand StructLeaf leaf;
} struct_leaf_s;

class StructHolder;
  rand struct_leaf_s wrap;
endclass

// --- No post_randomize when randomize() fails (#8881) ---

class FailInner;
  rand bit [14:0] p;
  int post_count;
  function void post_randomize;
    post_count++;
  endfunction
endclass

class FailOuter;
  rand bit [6:0] c;
  rand FailInner inner;
  int post_count;
  constraint bad {
    c > 100;
    c < 50;
  }
  function new();
    inner = new;
  endfunction
  function void post_randomize;
    post_count++;
  endfunction
endclass

class FailBase;
  rand bit [6:0] c;
endclass

class FailDerived extends FailBase;
  int post_count;
  function void post_randomize;
    post_count++;
  endfunction
endclass

module t;

  initial begin
    automatic int r;

    // Test: Inherited callbacks (no override)
    begin
      automatic DerivedNoOverride obj = new;
      r = obj.randomize();
      `checkd(r, 1);
      `checkd(obj.pre_count, 1);
      `checkd(obj.post_count, 1);
    end

    // Test: Partial override (pre overridden, post inherited)
    begin
      automatic DerivedPartialOverride obj = new;
      r = obj.randomize();
      `checkd(r, 1);
      `checkd(obj.derived_pre_count, 1);
      `checkd(obj.pre_count, 1);  // super.pre_randomize called
      `checkd(obj.post_count, 1);  // inherited post_randomize
    end

    // Test: Override both without super - base counts stay 0
    begin
      automatic DerivedOverrideBoth obj = new;
      r = obj.randomize();
      `checkd(r, 1);
      `checkd(obj.derived_pre_count, 1);
      `checkd(obj.derived_post_count, 1);
      `checkd(obj.pre_count, 0);  // base NOT called (no super)
      `checkd(obj.post_count, 0);  // base NOT called (no super)
    end

    // Test: Override only post, inherit pre
    begin
      automatic DerivedOverridePostOnly obj = new;
      r = obj.randomize();
      `checkd(r, 1);
      `checkd(obj.pre_count, 1);  // inherited pre_randomize called
      `checkd(obj.derived_post_count, 1);  // overridden post called
      `checkd(obj.post_count, 0);  // base post NOT called (no super)
    end

    // Test: Nested callbacks (3-level)
    begin
      automatic Level1 l1 = new;
      r = l1.randomize();
      `checkd(r, 1);
      `checkd(l1.pre_count, 1);
      `checkd(l1.post_count, 1);
      `checkd(l1.l2.pre_count, 1);
      `checkd(l1.l2.post_count, 1);
      `checkd(l1.l2.l3.pre_count, 1);
      `checkd(l1.l2.l3.post_count, 1);
    end

    // Test: Multiple randomizations
    begin
      automatic Level1 l1 = new;
      repeat (5) begin
        r = l1.randomize();
        `checkd(r, 1);
      end
      `checkd(l1.pre_count, 5);
      `checkd(l1.post_count, 5);
      `checkd(l1.l2.pre_count, 5);
      `checkd(l1.l2.post_count, 5);
      `checkd(l1.l2.l3.pre_count, 5);
      `checkd(l1.l2.l3.post_count, 5);
    end

    // Test: Cycle of rand class handles
    begin
      automatic CycA a = new;
      r = a.randomize();
      `checkd(r, 1);
      `checkd(a.pre_count, 1);
    end

    // Test: Cycle of rand class handles through a base class
    begin
      automatic CycDerivedA a = new;
      r = a.randomize();
      `checkd(r, 1);
    end

    // Test: Self-referencing rand dynamic array of class handles
    begin
      automatic CycNodeDyn n = new;
      automatic CycNodeDyn child = new;
      automatic bit [7:0] first_x;
      automatic bit changed = 0;
      r = n.randomize();
      `checkd(r, 1);
      n.kids = new[1];
      n.kids[0] = child;
      r = n.randomize();
      `checkd(r, 1);
      first_x = child.x;
      repeat (20) begin
        r = n.randomize();
        `checkd(r, 1);
        if (child.x != first_x) changed = 1;
      end
      `checkd(changed, 1);
    end

    // Test: Self-referencing fixed-size, queue, assoc, typedef, and 2D arrays
    begin
      automatic CycNodeFix nf = new;
      automatic CycNodeQ nq = new;
      automatic CycNodeQ nq_child = new;
      automatic CycNodeAssoc na = new;
      automatic CycNodeTd nt = new;
      automatic CycNode2D n2 = new;
      nf.kids[0] = new;
      nq.kids.push_back(nq_child);
      na.kids[3] = new;
      nt.kids = new[1];
      nt.kids[0] = new;
      n2.kids[0][0] = new;
      r = nf.randomize();
      `checkd(r, 1);
      r = nq.randomize();
      `checkd(r, 1);
      r = na.randomize();
      `checkd(r, 1);
      r = nt.randomize();
      `checkd(r, 1);
      r = n2.randomize();
      `checkd(r, 1);
    end

    // Test: Two-class cycle with a rand array of handles (both declaration orders)
    begin
      automatic CycArrA a = new;
      automatic CycArrB b = new;
      automatic CycArrRevA ra = new;
      automatic CycArrRevB rb = new;
      a.b = new[1];
      a.b[0] = b;
      r = a.randomize();
      `checkd(r, 1);
      ra.b = new[1];
      ra.b[0] = new;
      rb.a = ra;
      r = rb.randomize();
      `checkd(r, 1);
    end

    // Test: Cycle through an unpacked struct with a rand class handle
    begin
      automatic CycStructNode n = new;
      n.link.child = new;
      r = n.randomize();
      `checkd(r, 1);
    end

    // Test: Classes reached only via a 2D array or unpacked struct member
    begin
      automatic Arr2DHolder ah = new;
      automatic StructHolder sh = new;
      automatic bit [7:0] first_a;
      automatic bit [7:0] first_s;
      automatic bit changed_a = 0;
      automatic bit changed_s = 0;
      ah.kids[0][0] = new;
      sh.wrap.leaf = new;
      r = ah.randomize();
      `checkd(r, 1);
      r = sh.randomize();
      `checkd(r, 1);
      first_a = ah.kids[0][0].x;
      first_s = sh.wrap.leaf.x;
      repeat (20) begin
        r = ah.randomize();
        `checkd(r, 1);
        if (ah.kids[0][0].x != first_a) changed_a = 1;
        r = sh.randomize();
        `checkd(r, 1);
        if (sh.wrap.leaf.x != first_s) changed_s = 1;
      end
      `checkd(changed_a, 1);
      `checkd(changed_s, 1);
    end

    // Test: post_randomize is not called when randomize() fails (IEEE 18.6.3)
    begin
      automatic FailOuter obj = new;
      r = obj.randomize();
      `checkd(r, 0);
      r = obj.randomize() with {c == 1;};
      `checkd(r, 0);
      `checkd(obj.post_count, 0);
      `checkd(obj.inner.post_count, 0);
    end

    // Test: virtual post_randomize through base handle only on success
    begin
      automatic FailDerived d = new;
      automatic FailBase b = d;
      r = b.randomize() with {
        c > 100;
        c < 50;
      };
      `checkd(r, 0);
      `checkd(d.post_count, 0);
      r = b.randomize() with {c == 5;};
      `checkd(r, 1);
      `checkd(d.post_count, 1);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
