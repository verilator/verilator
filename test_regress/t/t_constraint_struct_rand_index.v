// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Constraints on a member of a struct array element selected by a random index

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define check_rand(cl, field, cond) \
begin \
   automatic longint prev_result; \
   automatic int ok; \
   if (!bit'(cl.randomize())) `stop; \
   prev_result = longint'(field); \
   if (!(cond)) `stop; \
   repeat(9) begin \
      longint result; \
      if (!bit'(cl.randomize())) `stop; \
      result = longint'(field); \
      if (!(cond)) `stop; \
      if (result != prev_result) ok = 1; \
      prev_result = result; \
   end \
   if (ok != 1) `stop; \
end
`define check_rand_with(cl, field, constr, cond) \
begin \
   automatic longint prev_result; \
   automatic int ok; \
   if (!bit'(cl.randomize() with { constr; })) `stop; \
   prev_result = longint'(field); \
   if (!(cond)) `stop; \
   repeat(9) begin \
      longint result; \
      if (!bit'(cl.randomize() with { constr; })) `stop; \
      result = longint'(field); \
      if (!(cond)) `stop; \
      if (result != prev_result) ok = 1; \
      prev_result = result; \
   end \
   if (ok != 1) `stop; \
end
// verilog_format: on

typedef struct {
  rand int a;
  rand int b;
} pair_t;

class Base;
  rand pair_t items[];
  constraint c_size {items.size() == 3;}
endclass

// Dynamic array, index expressions, constraint if
class Derived extends Base;
  rand int unsigned idx;
  rand bit sel;
  constraint c_idx {idx < 3;}
  constraint c_items {
    if (sel) {
      items[idx].a > 0 && items[idx].a < 100;
      items[(idx+1)%3].a inside {items[idx].a - 1, items[idx].a + 1};
    } else {
      items[idx].b > 0 && items[idx].b < 100;
      items[(idx+1)%3].b inside {items[idx].b - 1, items[idx].b + 1};
    }
  }
  function bit check();
    automatic int unsigned next = (idx + 1) % 3;
    if (items.size() != 3) return 0;
    if (sel)
      return items[idx].a > 0 && items[idx].a < 100
          && (items[next].a == items[idx].a - 1 || items[next].a == items[idx].a + 1);
    return items[idx].b > 0 && items[idx].b < 100
        && (items[next].b == items[idx].b - 1 || items[next].b == items[idx].b + 1);
  endfunction
endclass

typedef struct {
  rand bit [14:0] a;
  rand bit [6:0] b;
} elem_t;

// Fixed arrays with non-zero bounds, random index in the constraint condition
class Ascending;
  rand elem_t elems[1:3];
  rand bit [1:0] idx;
  constraint c_elems {
    elems[idx].a == 15'h7ffe;
    if (elems[idx].b > 7'd50) elems[idx].a[0] == 1'b0;
  }
endclass

class Descending;
  rand elem_t elems[3:1];
  rand int idx;
  constraint c_idx {idx inside {[1:3]};}
  constraint c_elems {(elems[idx].b == 7'd99) && (elems[idx].a == 15'(idx));}
endclass

// Fixed arrays with a negative bound
class Negative;
  rand elem_t elems[-1:1];
  rand elem_t revs[1:-1];
  rand int idx;
  constraint c_elems {
    elems[idx].a == 15'(idx + 2);
    revs[idx].b == 7'(idx + 5);
  }
endclass

typedef elem_t row_t[3];
typedef elem_t elem_dyn_t[];

// Multi-dimensional and typedef'd arrays, random indices narrower than int
class Grid;
  rand elem_t grid[2][3];
  rand row_t rows[1:2];
  rand elem_dyn_t dyn;
  rand bit r;
  rand bit [1:0] c;
  rand bit [1:0] k;
  constraint c_size {dyn.size() == 3;}
  constraint c_elems {
    grid[r][1].a == 15'd7;
    grid[1][c].b == 7'd8;
    rows[k][c].a == 15'd9;
    dyn[c].b == 7'd10;
  }
endclass

// Several arrays, a queue, a wide index, non-random lookup arrays
class Mixed;
  rand pair_t items[];
  rand pair_t others[$];
  rand pair_t single;
  pair_t lookup[];
  pair_t history[$];
  rand longint unsigned idx;
  constraint c_size {
    items.size() == 3;
    others.size() == 3;
  }
  constraint c_idx {idx < 3;}
  constraint c_items {
    items[idx].a == others[idx].b;
    single.a == items[idx].a;
    items[idx].a == lookup[idx].a;
    single.b == history[$].b;
  }
  function new();
    lookup = new[3];
    foreach (lookup[i]) lookup[i] = '{i + 5, 0};
    history = '{'{0, 11}, '{0, 12}};
  endfunction
endclass

// The index is kept within the array; an if whose condition does not use it is unaffected
class Bounds;
  rand pair_t items[];
  rand int idx;
  rand bit sel;
  rand int other;
  constraint c_size {items.size() == 3;}
  constraint c_items {
    items[idx].a == 1;
    if (sel) items[idx].b == 2;
    else other == 3;
    soft items[idx].b == 5;
  }
endclass

// A soft constraint yields to a hard one, also when its index is out of range
class SoftConflict;
  rand pair_t items[3];
  rand int idx;
  rand int other;
  constraint c_items {
    soft items[idx].a == 7;
    idx == 0;
    items[0].a == 8;
    soft items[other].b == 9;
    other == 3;
  }
endclass

// The index need not address an element where the select is not evaluated
class Unselected;
  rand pair_t empty[];
  rand int idx;
  rand bit sel;
  constraint c_size {empty.size() == 0;}
  constraint c_items {
    sel == 0;
    (sel ? empty[idx].a : 7) == 7;
    (!sel ? 7 : empty[idx].a) == 7;
    !(sel && empty[idx].a == 1);
    !sel || empty[idx].a == 1;
    (sel -> empty[idx].b == 1);
    if (sel) empty[idx].b == 2;
  }
endclass

class OutOfRange;
  rand pair_t items[3];
  rand int idx;
  constraint c_items {
    idx == 3;
    items[idx].a == 1;
  }
endclass

// A random index in the element list of a unique constraint
class Unique;
  rand pair_t items[3];
  rand int x;
  rand int idx;
  constraint c_items {unique {items[idx].a, x};}
endclass

// Members of nested structs, a struct array in an associative array
typedef struct {rand int a;} inner_t;
typedef struct {
  rand inner_t s;
  rand inner_t arr[2];
} outer_t;

class Nested;
  rand outer_t arr[3];
  rand outer_t dyn[];
  rand pair_t m[int][3];
  rand int idx;
  rand int j;
  constraint c_size {dyn.size() == 3;}
  constraint c_idx {
    idx inside {[0:2]};
    j inside {[0:1]};
  }
  constraint c_items {
    arr[idx].s.a == 1;
    dyn[idx].s.a == 2;
    arr[1].arr[j].a == 3;
    arr[idx].arr[j].a == 4;
    m[1][idx].b == 5;
  }
  function new();
    for (int i = 0; i < 3; ++i) m[1][i] = '{0, 0};
  endfunction
endclass

// Struct array of another object
class Holder;
  rand pair_t items[3];
endclass

class Outer;
  rand Holder holder;
  rand bit [1:0] idx;
  constraint c_items {holder.items[idx].a == 4;}
  function new();
    holder = new;
  endfunction
endclass

module t;
  initial begin
    automatic Derived d = new;
    automatic Ascending asc = new;
    automatic Descending desc = new;
    automatic Negative neg = new;
    automatic Mixed mixed = new;
    automatic Bounds bounds = new;
    automatic OutOfRange outOfRange = new;
    automatic SoftConflict softConflict = new;
    automatic Unselected unselected = new;
    automatic Outer outer = new;
    automatic Unique uniq = new;
    automatic Nested nested = new;
    automatic Grid grid = new;
    automatic pair_t lookup[3];
    automatic int unsigned k;
    automatic int ok;

    `check_rand(d, d.idx, d.check());

    `check_rand(asc, asc.idx, asc.idx != 0 && asc.elems[asc.idx].a == 15'h7ffe);
    `check_rand_with(asc, asc.idx, elems[idx].b == 7'd77,
                     asc.elems[asc.idx].a == 15'h7ffe && asc.elems[asc.idx].b == 7'd77);

    `check_rand(desc, desc.idx,
                desc.elems[desc.idx].b == 7'd99 && desc.elems[desc.idx].a == 15'(desc.idx));

    `check_rand_with(neg, neg.idx, idx inside {[-1:1]},
                     neg.elems[neg.idx].a == 15'(neg.idx + 2)
                     && neg.revs[neg.idx].b == 7'(neg.idx + 5));

    for (longint unsigned i = 0; i < 3; ++i) begin
      if (!bit'(mixed.randomize() with { idx == i; })) `stop;
      `checkd(mixed.items[i].a, int'(i) + 5);
      `checkd(mixed.others[i].b, mixed.items[i].a);
      `checkd(mixed.single.a, mixed.items[i].a);
      `checkd(mixed.single.b, 12);
    end

    foreach (lookup[i]) lookup[i] = '{i * 10 + 1, 0};
    ok = std::randomize(k) with {
      k < 3;
      lookup[k].a > 5;
    };
    `checkd(ok, 1);
    `checkd(lookup[k].a > 5, 1'b1);

    for (int i = 0; i < 3; ++i) begin
      if (!bit'(bounds.randomize() with { idx == i; sel == 1'b1; })) `stop;
      `checkd(bounds.items[i].a, 1);
      `checkd(bounds.items[i].b, 2);
      if (!bit'(bounds.randomize() with { idx == i; sel == 1'b0; })) `stop;
      `checkd(bounds.items[i].a, 1);
      `checkd(bounds.items[i].b, 5);
      `checkd(bounds.other, 3);
    end

    for (int i = 0; i < 3; ++i) begin
      if (!bit'(grid.randomize() with { c == 2'(i); k == 2'(i % 2 + 1); r == 1'(i % 2); })) `stop;
      `checkd(grid.grid[i % 2][1].a, 15'd7);
      `checkd(grid.grid[1][i].b, 7'd8);
      `checkd(grid.rows[i % 2 + 1][i].a, 15'd9);
      `checkd(grid.dyn[i].b, 7'd10);
    end

    // Element 1 cannot hold both arr[1].arr[j].a == 3 and arr[idx].arr[j].a == 4
    for (int i = 0; i < 3; i += 2) begin
      if (!bit'(nested.randomize() with { idx == i; j == i / 2; })) `stop;
      `checkd(nested.arr[i].s.a, 1);
      `checkd(nested.dyn[i].s.a, 2);
      `checkd(nested.arr[1].arr[i / 2].a, 3);
      `checkd(nested.arr[i].arr[i / 2].a, 4);
      `checkd(nested.m[1][i].b, 5);
    end

    `check_rand(outer, outer.idx, outer.idx < 3 && outer.holder.items[outer.idx].a == 4);

    ok = outOfRange.randomize();
    `checkd(ok, 0);

    `check_rand_with(uniq, uniq.idx, idx inside {[0:2]}, uniq.items[uniq.idx].a != uniq.x);
    ok = uniq.randomize() with {idx == 3;};
    `checkd(ok, 0);

    ok = softConflict.randomize();
    `checkd(ok, 1);
    `checkd(softConflict.items[0].a, 8);

    ok = unselected.randomize();
    `checkd(ok, 1);
    `checkd(unselected.empty.size(), 0);

    // The bounds of [1:3] are reachable, outside them is not
    ok = asc.randomize() with {idx == 3;};
    `checkd(ok, 1);
    `checkd(asc.elems[3].a, 15'h7ffe);
    ok = asc.randomize() with {idx == 1;};
    `checkd(ok, 1);
    `checkd(asc.elems[1].a, 15'h7ffe);
    ok = asc.randomize() with {idx == 0;};
    `checkd(ok, 0);
    ok = neg.randomize() with {idx == -1;};
    `checkd(ok, 1);
    `checkd(neg.elems[-1].a, 15'd1);
    `checkd(neg.revs[-1].b, 7'd4);
    ok = neg.randomize() with {idx == 2;};
    `checkd(ok, 0);
    ok = neg.randomize() with {idx == -2;};
    `checkd(ok, 0);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
