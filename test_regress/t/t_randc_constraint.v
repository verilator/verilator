// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

// Test: randc variables with additional constraints limiting values
// IEEE 1800-2023 18.4.2: randc cyclic behavior over constrained domain

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define check_range(gotv,minv,maxv) do if ((gotv) < (minv) || (gotv) > (maxv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d-%0d\n", `__FILE__,`__LINE__, (gotv), (minv), (maxv)); `stop; end while(0);
// verilog_format: on

class RandcRange;
  randc bit [3:0] value;  // 4-bit: unconstrained domain = 0-15

  constraint c_range {
    value >= 3;
    value <= 10;
  }

  function void test_cyclic;
    automatic int count[16];
    automatic int domain_size = 8;  // values 3..10
    automatic int randomize_result;
    $display("Test randc with range constraint [3:10]");
    // Run 3 full cycles
    for (int trial = 0; trial < 3; ++trial) begin
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        `check_range(value, 3, 10);
        ++count[value];
      end
    end
    // After 3 full cycles, each value in [3,10] should appear exactly 3 times
    for (int v = 3; v <= 10; ++v) begin
      `checkd(count[v], 3);
    end
    // Values outside [3,10] should never appear
    for (int v = 0; v < 3; ++v) begin
      `checkd(count[v], 0);
    end
    for (int v = 11; v < 16; ++v) begin
      `checkd(count[v], 0);
    end
  endfunction

  // Inline constraints on the randc variable change its constraint set, so switching between
  // plain and inline calls, even mid-cycle, starts a new cycle (IEEE 1800-2023 18.4.2)
  function void test_mixed;
    automatic int count[16];
    automatic int randomize_result;
    // Test randc alternating plain and inline-constrained randomize()
    for (int trial = 0; trial < 3; ++trial) begin
      // Leave the plain cycle half used so cycle resets are noticeable
      for (int i = 0; i < 4; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        `check_range(value, 3, 10);
      end
      count = '{default: 0};
      for (int i = 0; i < 4; ++i) begin
        randomize_result = randomize() with {value inside {[4 : 7]};};
        `checkd(randomize_result, 1);
        ++count[value];
      end
      for (int v = 4; v <= 7; ++v) begin
        `checkd(count[v], 1);
      end
      count = '{default: 0};
      for (int i = 0; i < 8; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        ++count[value];
      end
      for (int v = 3; v <= 10; ++v) begin
        `checkd(count[v], 1);
      end
    end
  endfunction
endclass

class RandcSmall;
  randc bit [1:0] val;  // 4 possible values: 0,1,2,3
  constraint c_exclude {val != 0;}  // 3 valid values: 1,2,3

  function void test_cyclic;
    automatic int count[4];
    automatic int domain_size = 3;
    automatic int randomize_result;
    $display("Test randc with exclude constraint (val != 0)");
    // Run 4 full cycles
    for (int trial = 0; trial < 4; ++trial) begin
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        `checkd(val == 0, 0);
        ++count[val];
      end
    end
    // After 4 full cycles, each of 1,2,3 should appear exactly 4 times
    `checkd(count[0], 0);
    for (int v = 1; v <= 3; ++v) begin
      `checkd(count[v], 4);
    end
  endfunction
endclass

// Test: Inheritance - parent randc with constraint, child inherits
class RandcParent;
  randc bit [2:0] code;  // 8 values: 0-7
  constraint c_positive {code > 0;}  // 7 valid values: 1-7

  function void test_cyclic;
    automatic int count[8];
    automatic int domain_size = 7;
    automatic int randomize_result;
    $display("Test randc parent with constraint (code > 0)");
    for (int trial = 0; trial < 3; ++trial) begin
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        `checkd(code == 0, 0);
        ++count[code];
      end
    end
    for (int v = 1; v <= 7; ++v) begin
      `checkd(count[v], 3);
    end
    `checkd(count[0], 0);
  endfunction
endclass

class RandcChild extends RandcParent;
  // Inherits randc code and c_positive constraint
  constraint c_upper {code <= 5;}  // Further restrict: 1-5 (5 values)

  function void test_cyclic;
    automatic int count[8];
    automatic int domain_size = 5;
    automatic int randomize_result;
    $display("Test randc child with inherited + additional constraint (1 <= code <= 5)");
    for (int trial = 0; trial < 4; ++trial) begin
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        `check_range(code, 1, 5);
        ++count[code];
      end
    end
    for (int v = 1; v <= 5; ++v) begin
      `checkd(count[v], 4);
    end
    for (int v = 6; v <= 7; ++v) begin
      `checkd(count[v], 0);
    end
  endfunction
endclass

// Test: constraint_mode() interaction
// Verifies randc cyclic behavior adapts when constraints are toggled at runtime.
// Note: randc cycles are continuous, not per-phase, so we verify constraint
// enforcement and that all valid values eventually appear rather than exact counts.
class RandcModeSwitch;
  randc bit [1:0] x;  // 4 values: 0-3
  constraint c_nonzero {x != 0;}  // 3 valid values: 1,2,3

  function void test_mode_switch;
    automatic int randomize_result;
    automatic bit seen_zero;

    // Phase 1: constraint ON -> x should never be 0, and all of {1,2,3} should appear
    $display("Test constraint_mode: phase 1 (constraint ON)");
    begin
      automatic bit seen[4] = '{0, 0, 0, 0};
      // Run 2 full cycles (6 calls) to ensure all constrained values appear
      for (int i = 0; i < 6; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        `checkd(x == 0, 0);
        seen[x] = 1;
      end
      for (int v = 1; v <= 3; ++v) begin
        `checkd(seen[v], 1);
      end
    end

    // Phase 2: constraint OFF -> x=0 should eventually appear
    $display("Test constraint_mode: phase 2 (constraint OFF)");
    c_nonzero.constraint_mode(0);
    seen_zero = 0;
    // Run enough calls (2 full cycles of 4 + margin) to see all values
    for (int i = 0; i < 12; ++i) begin
      randomize_result = randomize();
      `checkd(randomize_result, 1);
      if (x == 0) seen_zero = 1;
    end
    `checkd(seen_zero, 1);

    // Phase 3: constraint back ON -> x should never be 0 again
    $display("Test constraint_mode: phase 3 (constraint ON again)");
    c_nonzero.constraint_mode(1);
    for (int i = 0; i < 9; ++i) begin
      randomize_result = randomize();
      `checkd(randomize_result, 1);
      `checkd(x == 0, 0);
    end
  endfunction
endclass

// Test: Enum randc with constraint excluding some values
// Use a 2-bit enum where all bit values are valid enum members,
// so the solver domain matches the enum domain exactly.
class RandcEnumConstrained;
  typedef enum bit [1:0] {
    RED = 0,
    GREEN = 1,
    BLUE = 2,
    WHITE = 3
  } color_t;

  randc color_t color;
  constraint c_no_white {color != WHITE;}  // 3 valid: RED, GREEN, BLUE

  function void test_cyclic;
    automatic int count[4] = '{0, 0, 0, 0};
    automatic int domain_size = 3;
    automatic int randomize_result;
    $display("Test randc enum with constraint (exclude WHITE)");
    for (int trial = 0; trial < 4; ++trial) begin
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        `checkd(color == WHITE, 0);
        ++count[color];
      end
    end
    for (int v = 0; v <= 2; ++v) begin
      `checkd(count[v], 4);
    end
    `checkd(count[3], 0);
  endfunction
endclass

// Test: Deep cyclic - full 4-bit range 0:15 (16 values, no constraint)
class RandcDeep;
  randc bit [3:0] val;

  function void test_cyclic;
    automatic int count[16];
    automatic int domain_size = 16;
    automatic int randomize_result;
    $display("Test randc deep cyclic [0:15] (16 values)");
    // Run 3 full cycles
    for (int trial = 0; trial < 3; ++trial) begin
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        ++count[val];
      end
    end
    // Each value 0..15 should appear exactly 3 times
    for (int v = 0; v < 16; ++v) begin
      `checkd(count[v], 3);
    end
  endfunction
endclass

// Object holding a randc variable, reached through handles below
class RandcItem;
  randc bit [1:0] v;  // 4 values: 0-3
endclass

// Test: randc cycles over successive randomize() with inline constraints
class RandcInline;
  randc bit [3:0] value;

  function void test_cyclic;
    automatic int count[16];
    automatic int domain_size = 4;  // values 4..7
    automatic int randomize_result;
    $display("Test randc with inline constraint [4:7]");
    // Run 3 full cycles
    for (int trial = 0; trial < 3; ++trial) begin
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = randomize() with {value inside {[4 : 7]};};
        `checkd(randomize_result, 1);
        ++count[value];
      end
    end
    for (int v = 4; v <= 7; ++v) begin
      `checkd(count[v], 3);
    end
  endfunction
endclass

// Test: randc reached through nested handles and handle arrays cycles per object
class RandcNested;
  rand RandcItem it = new;
endclass

class RandcNestedHolder;
  rand RandcNested n = new;
  rand RandcItem arr[1];

  function new;
    arr[0] = new;
  endfunction

  function void test_cyclic;
    automatic int count_n[4] = '{0, 0, 0, 0};
    automatic int count_a[4] = '{0, 0, 0, 0};
    automatic int domain_size = 3;  // values 1..3
    automatic int randomize_result;
    $display("Test randc through a nested handle and a handle array");
    // Run 3 full cycles
    for (int trial = 0; trial < 3; ++trial) begin
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = randomize() with {
          n.it.v != 0;
          arr[0].v != 0;
        };
        `checkd(randomize_result, 1);
        ++count_n[n.it.v];
        ++count_a[arr[0].v];
      end
    end
    `checkd(count_n[0], 0);
    `checkd(count_a[0], 0);
    for (int v = 1; v <= 3; ++v) begin
      `checkd(count_n[v], 3);
      `checkd(count_a[v], 3);
    end
  endfunction
endclass

// Test: a static randc variable has one cycle shared by all objects
class RandcStatic;
  static randc bit [1:0] value;
  constraint c_nonzero {value != 0;}  // 3 valid values: 1,2,3

  function void test_cyclic;
    automatic RandcStatic other = new;
    automatic int count[4];
    automatic int domain_size = 3;
    automatic int randomize_result;
    $display("Test static randc randomized through two objects");
    // Run 3 full cycles, alternating between the objects; each cycle covers every value
    for (int trial = 0; trial < 3; ++trial) begin
      count = '{0, 0, 0, 0};
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = i[0] ? other.randomize() : randomize();
        `checkd(randomize_result, 1);
        ++count[value];
      end
      `checkd(count[0], 0);
      for (int v = 1; v <= 3; ++v) begin
        `checkd(count[v], 1);
      end
    end
  endfunction
endclass

// Test: a static randc variable with no constraint has one cycle shared by all objects,
// also of derived classes
typedef class RandcStaticUnconstrainedChild;
class RandcStaticUnconstrained;
  static randc bit [1:0] value;

  function void test_cyclic;
    automatic RandcStaticUnconstrainedChild other = new;
    automatic int count[4];
    automatic int domain_size = 4;
    automatic int randomize_result;
    $display("Test unconstrained static randc randomized through base and derived objects");
    for (int trial = 0; trial < 3; ++trial) begin
      count = '{0, 0, 0, 0};
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = i[0] ? other.randomize() : randomize();
        `checkd(randomize_result, 1);
        ++count[value];
      end
      for (int v = 0; v <= 3; ++v) begin
        `checkd(count[v], 1);
      end
    end
  endfunction
endclass

class RandcStaticUnconstrainedChild extends RandcStaticUnconstrained;
endclass

class RandcArrHolder;
  rand RandcItem arr[1];

  function new(RandcItem item);
    arr[0] = item;
  endfunction
endclass

// Test: randc of objects shared by two holders, through a handle, a handle array and a
// handle array of a handle, has one cycle per object
class RandcShared;
  rand RandcItem h;
  rand RandcItem arr[1];
  rand RandcArrHolder n;
  constraint c_nonzero {
    h.v != 0;
    foreach (arr[i]) arr[i].v != 0;
    n.arr[0].v != 0;
  }  // 3 valid values: 1,2,3

  function new(RandcItem item_h, RandcItem item_arr, RandcItem item_n);
    h = item_h;
    arr[0] = item_arr;
    n = new(item_n);
  endfunction

  function void test_cyclic;
    automatic RandcShared other = new(h, arr[0], n.arr[0]);
    automatic int count_h[4];
    automatic int count_a[4];
    automatic int count_n[4];
    automatic int domain_size = 3;
    automatic int randomize_result;
    $display("Test randc of objects shared by two holders");
    // Run 3 full cycles, alternating between the holders; each cycle covers every value
    for (int trial = 0; trial < 3; ++trial) begin
      count_h = '{0, 0, 0, 0};
      count_a = '{0, 0, 0, 0};
      count_n = '{0, 0, 0, 0};
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = i[0] ? other.randomize() : randomize();
        `checkd(randomize_result, 1);
        ++count_h[h.v];
        ++count_a[arr[0].v];
        ++count_n[n.arr[0].v];
      end
      `checkd(count_h[0], 0);
      `checkd(count_a[0], 0);
      `checkd(count_n[0], 0);
      for (int v = 1; v <= 3; ++v) begin
        `checkd(count_h[v], 1);
        `checkd(count_a[v], 1);
        `checkd(count_n[v], 1);
      end
    end
  endfunction
endclass

// Test: a static randc variable reached through handles to different objects has one cycle
class RandcStaticItem;
  static randc bit [1:0] sv;
endclass

class RandcStaticHandle;
  rand RandcStaticItem h = new;
  constraint c_nonzero {h.sv != 0;}  // 3 valid values: 1,2,3

  function void test_cyclic;
    automatic RandcStaticHandle other = new;
    automatic int count[4];
    automatic int domain_size = 3;
    automatic int randomize_result;
    $display("Test static randc reached through handles to different objects");
    // Run 3 full cycles, alternating between the holders; each cycle covers every value
    for (int trial = 0; trial < 3; ++trial) begin
      count = '{0, 0, 0, 0};
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = i[0] ? other.randomize() : randomize();
        `checkd(randomize_result, 1);
        ++count[RandcStaticItem::sv];
      end
      `checkd(count[0], 0);
      for (int v = 1; v <= 3; ++v) begin
        `checkd(count[v], 1);
      end
    end
  endfunction
endclass

class RandcCopy;
  randc bit [1:0] v;
  constraint c_nonzero {v != 0;}  // 3 valid values: 1,2,3

  function void test_cyclic;
    automatic RandcCopy copy;
    automatic int count_src[4] = '{0, 0, 0, 0};
    automatic int count_copy[4] = '{0, 0, 0, 0};
    automatic int randomize_result;
    $display("Test randc of a shallow copy");
    randomize_result = randomize();
    `checkd(randomize_result, 1);
    ++count_src[v];
    ++count_copy[v];
    copy = new this;
    for (int i = 0; i < 2; ++i) begin
      randomize_result = copy.randomize();
      `checkd(randomize_result, 1);
      ++count_copy[copy.v];
      randomize_result = randomize();
      `checkd(randomize_result, 1);
      ++count_src[v];
    end
    for (int val = 1; val <= 3; ++val) begin
      `checkd(count_src[val], 1);
      `checkd(count_copy[val], 1);
    end
  endfunction
endclass

// Test: inline constraints not naming the randc variable leave its cycle alone
class RandcUnrelatedInline;
  randc bit [1:0] v;
  rand bit [3:0] x;
  constraint c_nonzero {v != 0;}

  function void test_cyclic;
    automatic int count[4];
    automatic int domain_size = 3;
    automatic int randomize_result;
    $display("Test randc alternating plain and unrelated inline-constrained randomize()");
    for (int trial = 0; trial < 3; ++trial) begin
      count = '{0, 0, 0, 0};
      for (int i = 0; i < domain_size; ++i) begin
        if ((trial * domain_size + i) % 2 == 0) begin
          randomize_result = randomize();
        end
        else begin
          randomize_result = randomize() with {x < 5;};
          `checkd(x < 5, 1);
        end
        `checkd(randomize_result, 1);
        ++count[v];
      end
      `checkd(count[0], 0);
      for (int val = 1; val <= 3; ++val) begin
        `checkd(count[val], 1);
      end
    end
  endfunction
endclass

// Test: constraint changes on a randc member of a handle array element start a new cycle
class RandcArrModeSwitch;
  rand RandcItem arr[1];
  constraint c_nonzero {arr[0].v != 0;}

  function new;
    arr[0] = new;
  endfunction

  function void test_mode_switch;
    automatic int count[4];
    automatic int randomize_result;
    $display("Test constraint_mode on a randc member of a handle array element");
    for (int trial = 0; trial < 3; ++trial) begin
      c_nonzero.constraint_mode(1);
      for (int i = 0; i < 2; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        `checkd(arr[0].v == 0, 0);
      end
      c_nonzero.constraint_mode(0);
      count = '{0, 0, 0, 0};
      for (int i = 0; i < 4; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        ++count[arr[0].v];
      end
      for (int v = 0; v <= 3; ++v) begin
        `checkd(count[v], 1);
      end
    end
  endfunction
endclass

// Test: randc of an element of a large handle array cycles
class RandcLargeHandleArray;
  rand RandcItem arr[100];
  constraint c_nonzero {arr[20].v != 0;}

  function new;
    foreach (arr[i]) arr[i] = new;
  endfunction

  function void test_cyclic;
    automatic int count[4];
    automatic int domain_size = 3;
    automatic int randomize_result;
    $display("Test randc of an element of a large handle array");
    for (int trial = 0; trial < 3; ++trial) begin
      count = '{0, 0, 0, 0};
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        ++count[arr[20].v];
      end
      `checkd(count[0], 0);
      for (int v = 1; v <= 3; ++v) begin
        `checkd(count[v], 1);
      end
    end
  endfunction
endclass

// Object with a constrained randc variable, reached through holders below
class RandcConstrainedItem;
  randc bit [1:0] v;
  rand bit [3:0] w;
  constraint c_nonzero {
    v != 0;  // 3 valid values: 1,2,3
    w >= 4'(v);
  }
endclass

// Does not constrain the item's v
class RandcConstrainedHolder;
  rand RandcConstrainedItem item;
  constraint c_w {item.w < 8;}

  function new(RandcConstrainedItem item);
    this.item = item;
  endfunction
endclass

class RandcElemsHolder;
  rand RandcItem elems[1];
  constraint c_nonzero {elems[0].v != 0;}  // 3 valid values: 1,2,3

  function new(RandcItem item);
    elems[0] = item;
  endfunction
endclass

class RandcItemsHolder;
  rand RandcItem items[1];
  constraint c_nonzero {items[0].v != 0;}  // 3 valid values: 1,2,3

  function new(RandcItem item);
    items[0] = item;
  endfunction
endclass

// Test: randc of an object reached through differently named paths has one cycle
class RandcPaths;
  function void test_cyclic;
    automatic RandcConstrainedItem item = new;
    automatic RandcConstrainedHolder holder = new(item);
    automatic RandcItem elem = new;
    automatic RandcElemsHolder elems_holder = new(elem);
    automatic RandcItemsHolder items_holder = new(elem);
    automatic int count[4];
    automatic int count_elem[4];
    automatic int domain_size = 3;
    automatic int randomize_result;
    $display("Test randc of an object reached through differently named paths");
    // Run 3 full cycles, alternating between the paths
    for (int trial = 0; trial < 3; ++trial) begin
      count = '{0, 0, 0, 0};
      count_elem = '{0, 0, 0, 0};
      for (int i = 0; i < domain_size; ++i) begin
        randomize_result = i[0] ? holder.randomize() : item.randomize();
        `checkd(randomize_result, 1);
        ++count[item.v];
        randomize_result = i[0] ? items_holder.randomize() : elems_holder.randomize();
        `checkd(randomize_result, 1);
        ++count_elem[elem.v];
      end
      `checkd(count[0], 0);
      `checkd(count_elem[0], 0);
      for (int v = 1; v <= 3; ++v) begin
        `checkd(count[v], 1);
        `checkd(count_elem[v], 1);
      end
    end
  endfunction
endclass

// Test: constraint changes in a foreach under an if start new cycles, for each handle array kind
class RandcCondForeach;
  rand RandcItem dyn[];
  rand RandcItem q[$];
  rand RandcItem aa[int];
  bit enable;
  constraint c_nonzero {
    if (enable) {
      foreach (dyn[i]) dyn[i].v != 0;
      foreach (q[i]) q[i].v != 0;
      foreach (aa[k]) aa[k].v != 0;
    }
  }

  function new;
    RandcItem item;
    dyn = new[2];
    foreach (dyn[i]) dyn[i] = new;
    for (int i = 0; i < 2; ++i) begin
      item = new;
      q.push_back(item);
    end
    aa[5] = new;
    aa[10] = new;
  endfunction

  function void test_mode_switch;
    automatic int count[6][4];
    automatic int randomize_result;
    automatic RandcItem all[6] = '{dyn[0], dyn[1], q[0], q[1], aa[5], aa[10]};
    $display("Test constraint change in a foreach under an if on handle array elements");
    for (int trial = 0; trial < 3; ++trial) begin
      // Leave the cycle half used
      enable = 1;
      for (int i = 0; i < 2; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        foreach (all[e]) `checkd(all[e].v == 0, 0);
      end
      enable = 0;
      count = '{default: 0};
      for (int i = 0; i < 4; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        foreach (all[e]) ++count[e][all[e].v];
      end
      foreach (count[e]) begin
        for (int v = 0; v <= 3; ++v) begin
          `checkd(count[e][v], 1);
        end
      end
    end
  endfunction
endclass

// Test: constraint changes with a unique under an if start a new cycle
class RandcUniqueCond;
  randc bit [1:0] v;
  rand bit [1:0] w;
  bit enable;
  constraint c_unique {
    w == 0;
    if (enable) {
      unique {v, w};
    }
  }

  function void test_mode_switch;
    automatic int count[4];
    automatic int randomize_result;
    $display("Test constraint change with a unique under an if");
    for (int trial = 0; trial < 3; ++trial) begin
      // Leave the cycle half used
      enable = 1;
      for (int i = 0; i < 2; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        `checkd(v == 0, 0);
      end
      enable = 0;
      count = '{default: 0};
      for (int i = 0; i < 4; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        ++count[v];
      end
      for (int i = 0; i <= 3; ++i) `checkd(count[i], 1);
    end
  endfunction
endclass

// Test: a change linked to randc only through another variable keeps the cycle until no value
// remains (IEEE 1800-2023 18.4.2)
class RandcLinked;
  randc bit [1:0] v;
  rand bit [1:0] x;
  constraint c_eq {v == x;}
  constraint c_zero {x == 0;}

  function void test_exhaustion;
    automatic int randomize_result;
    $display("Test a linked change restarting the cycle through exhaustion");
    for (int trial = 0; trial < 3; ++trial) begin
      // Use up 0
      c_zero.constraint_mode(0);
      do begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
      end while (v != 0);
      // Only 0 is valid, so the cycle restarts
      c_zero.constraint_mode(1);
      randomize_result = randomize();
      `checkd(randomize_result, 1);
      `checkd(v, 0);
    end
  endfunction
endclass

// Test: swapping the roles of randc variables in one constraint starts new cycles
class RandcSwap;
  rand RandcItem items[2];
  bit sel;
  constraint c_roles {items[sel].v != 0 && items[!sel].v != 1;}

  function new;
    foreach (items[i]) items[i] = new;
  endfunction

  function void test_swap;
    automatic int count[4];
    automatic int randomize_result;
    $display("Test swapping the roles of randc variables in one constraint");
    for (int trial = 0; trial < 3; ++trial) begin
      // Leave the cycle half used
      for (int i = 0; i < 2; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
      end
      sel = !sel;
      count = '{default: 0};
      for (int i = 0; i < 3; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        ++count[items[0].v];
      end
      // Now items[0].v != sel
      for (int v = 0; v <= 3; ++v) `checkd(count[v], v == int'(sel) ? 0 : 1);
    end
  endfunction
endclass

// Test: a holder variable named like one of the item is a different variable
class RandcOuterItem;
  randc bit [1:0] v;
  rand bit [1:0] w;
  constraint c_w {w == 1;}
endclass

class RandcOuterHolder;
  rand RandcOuterItem item;
  rand bit [1:0] w;
  constraint c_w {w == 0;}
  constraint c_item {item.v > item.w;}
  constraint c_own {item.v > w;}

  function new;
    item = new;
  endfunction

  function void test_outer_name;
    automatic int count[4];
    automatic int randomize_result;
    $display("Test a holder variable named like a variable of the item");
    for (int trial = 0; trial < 3; ++trial) begin
      // Use up the cycle under c_item
      c_item.constraint_mode(1);
      c_own.constraint_mode(0);
      for (int i = 0; i < 2; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        `checkd(item.v > 1, 1);
      end
      c_item.constraint_mode(0);
      c_own.constraint_mode(1);
      count = '{default: 0};
      for (int i = 0; i < 3; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        ++count[item.v];
      end
      for (int i = 1; i <= 3; ++i) `checkd(count[i], 1);
    end
  endfunction
endclass

// Constrains the item's v against a variable of the holder itself
class RandcLimHolder;
  rand RandcItem item;
  rand bit [1:0] lim;
  constraint c_lim {item.v != lim;}

  function new(RandcItem item);
    this.item = item;
  endfunction
endclass

class RandcRootA;
  rand RandcLimHolder a;

  function new(RandcLimHolder holder);
    a = holder;
  endfunction
endclass

class RandcRootB;
  rand RandcLimHolder b;

  function new(RandcLimHolder holder);
    b = holder;
  endfunction
endclass

// Test: a constraint naming randc and a variable of another object has one cycle through
// differently named paths
class RandcOtherObject;
  function void test_cyclic;
    automatic RandcItem item = new;
    automatic RandcLimHolder holder = new(item);
    automatic RandcRootA root_a = new(holder);
    automatic RandcRootB root_b = new(holder);
    automatic int count[4];
    automatic int randomize_result;
    $display("Test randc constrained against another object through differently named paths");
    for (int trial = 0; trial < 3; ++trial) begin
      count = '{default: 0};
      for (int i = 0; i < 4; ++i) begin
        randomize_result = i[0] ? root_b.randomize() : root_a.randomize();
        `checkd(randomize_result, 1);
        ++count[item.v];
      end
      for (int v = 0; v <= 3; ++v) `checkd(count[v], 1);
    end
    for (int trial = 0; trial < 3; ++trial) begin
      count = '{default: 0};
      for (int i = 0; i < 4; ++i) begin
        randomize_result = i[0] ? root_b.randomize() with {b.item.v != b.lim;}
                                : root_a.randomize() with {a.item.v != a.lim;};
        `checkd(randomize_result, 1);
        ++count[item.v];
      end
      for (int v = 0; v <= 3; ++v) `checkd(count[v], 1);
    end
  endfunction
endclass

// Test: one randc variable running out of values restarts only its own cycle
class RandcExhaustOne;
  randc bit [1:0] v;
  randc bit [1:0] w;
  constraint c_v {v < 2;}  // 2 valid values: 0,1
  constraint c_w {w != 0;}  // 3 valid values: 1,2,3

  function void test_cyclic;
    automatic int count[4];
    automatic int randomize_result;
    $display("Test one randc variable running out of values");
    for (int trial = 0; trial < 3; ++trial) begin
      count = '{default: 0};
      for (int i = 0; i < 3; ++i) begin
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        ++count[w];
      end
      `checkd(count[0], 0);
      for (int v = 1; v <= 3; ++v) `checkd(count[v], 1);
    end
  endfunction
endclass

// Test: an unsatisfiable randomize() not caused by the cycle does not restart it
class RandcUnsat;
  randc bit [1:0] v;
  rand bit [1:0] x;
  bit [1:0] lim = 3;
  constraint c_nonzero {v != 0;}  // 3 valid values: 1,2,3
  constraint c_lim {x < lim;}

  function void test_cyclic;
    automatic int count[4];
    automatic int randomize_result;
    $display("Test an unsatisfiable randomize keeping the randc cycle");
    for (int trial = 0; trial < 3; ++trial) begin
      count = '{default: 0};
      for (int i = 0; i < 3; ++i) begin
        if (i == 1) begin
          lim = 0;
          randomize_result = randomize();
          `checkd(randomize_result, 0);
          lim = 3;
        end
        randomize_result = randomize();
        `checkd(randomize_result, 1);
        ++count[v];
      end
      `checkd(count[0], 0);
      for (int v = 1; v <= 3; ++v) `checkd(count[v], 1);
    end
  endfunction
endclass

module t;
  RandcRange rr;
  RandcSmall rs;
  RandcParent rp;
  RandcChild rc;
  RandcModeSwitch rms;
  RandcEnumConstrained rec;
  RandcDeep rd;
  RandcInline ri;
  RandcNestedHolder rnh;
  RandcStatic rst;
  RandcStaticUnconstrained rstu;
  RandcShared rsh;
  RandcItem shared_h, shared_a, shared_n;
  RandcStaticHandle rsth;
  RandcCopy rcp;
  RandcUnrelatedInline rui;
  RandcArrModeSwitch rams;
  RandcLargeHandleArray rlha;
  RandcPaths rpa;
  RandcCondForeach rcf;
  RandcUniqueCond ruc;
  RandcLinked rl;
  RandcSwap rsw;
  RandcOuterHolder roh;
  RandcOtherObject roo;
  RandcExhaustOne reo;
  RandcUnsat ru;

  initial begin
    rr = new;
    rr.test_cyclic();
    rr.test_mixed();

    rs = new;
    rs.test_cyclic();

    rp = new;
    rp.test_cyclic();

    rc = new;
    rc.test_cyclic();

    rms = new;
    rms.test_mode_switch();

    rec = new;
    rec.test_cyclic();

    rd = new;
    rd.test_cyclic();

    ri = new;
    ri.test_cyclic();

    rnh = new;
    rnh.test_cyclic();

    rst = new;
    rst.test_cyclic();

    rstu = new;
    rstu.test_cyclic();

    shared_h = new;
    shared_a = new;
    shared_n = new;
    rsh = new(shared_h, shared_a, shared_n);
    rsh.test_cyclic();

    rsth = new;
    rsth.test_cyclic();

    rcp = new;
    rcp.test_cyclic();

    rui = new;
    rui.test_cyclic();

    rams = new;
    rams.test_mode_switch();

    rlha = new;
    rlha.test_cyclic();

    rpa = new;
    rpa.test_cyclic();

    rcf = new;
    rcf.test_mode_switch();

    ruc = new;
    ruc.test_mode_switch();

    rl = new;
    rl.test_exhaustion();

    rsw = new;
    rsw.test_swap();

    roh = new;
    roh.test_outer_name();

    roo = new;
    roo.test_cyclic();

    reo = new;
    reo.test_cyclic();

    ru = new;
    ru.test_cyclic();

    $write("*-* All Finished *-*\n");
    $finish();
  end
endmodule
