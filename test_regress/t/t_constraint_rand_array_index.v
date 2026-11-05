// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define check_range(gotv,minv,maxv) do if ((gotv) < (minv) || (gotv) > (maxv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d-%0d\n", `__FILE__,`__LINE__, (gotv), (minv), (maxv)); `stop; end while(0);
`define check_calls(obj, cond) \
  repeat (16) begin \
    automatic int randomize_result = obj.randomize(); \
    `checkd(randomize_result, 1); \
    `checkd(cond, 1'b1); \
  end
// verilog_format: on

// Test that rand variables used as array indices in constraints are treated
// as symbolic in the solver, not evaluated at C++ constraint setup time.

class RandArrayIndexTest;
  rand bit [1:0] idx;
  rand bit [7:0] data [4];
  rand bit [7:0] selected_value;

  constraint solve_order { solve idx before selected_value; }
  constraint value_match { selected_value == data[idx]; }
  constraint data_values {
    foreach (data[i]) {
      data[i] inside {[8'd10:8'd50]};
    }
  }
endclass

// Cast index into a random dynamic array and queue
class RandDynIndexCastTest;
  rand bit [1:0] idx;
  rand bit [7:0] dyn[];
  rand bit [7:0] q[$];
  rand bit [7:0] dyn_value;
  rand bit [7:0] q_value;

  constraint sizes { dyn.size() == 4; q.size() == 4; }
  constraint value_match {
    dyn_value == dyn[int'(idx)];
    q_value == q[32'(idx)];
  }
endclass

typedef struct {
  bit [3:0] tag;
} InnerStruct;

typedef struct {
  InnerStruct inner;
} MiddleStruct;

typedef struct {
  MiddleStruct mid;
} OuterStruct;

// Doubly-nested struct field in a rand array (issue #8961)
class RandNestedStructIndexTest;
  int idx = 2;
  rand MiddleStruct arr[4];
  rand OuterStruct deep[4];
  constraint c { arr[idx].inner.tag == 4'h5; }
  constraint c_deep { deep[idx + 1].mid.inner.tag == 4'h6; }
endclass

module t;
  initial begin
    int randomize_result;
    RandNestedStructIndexTest sobj;
    static RandArrayIndexTest obj = new();
    RandDynIndexCastTest cobj;
    repeat (20) begin
      randomize_result = obj.randomize();
      `checkd(randomize_result, 1);
      `checkd(obj.selected_value, obj.data[obj.idx]);
      `check_range(obj.selected_value, 8'd10, 8'd50)
    end
    cobj = new();
    repeat (20) begin
      randomize_result = cobj.randomize();
      `checkd(randomize_result, 1);
      `checkd(cobj.dyn_value, cobj.dyn[cobj.idx]);
      `checkd(cobj.q_value, cobj.q[cobj.idx]);
    end
    sobj = new();
    repeat (20) begin
      randomize_result = sobj.randomize();
      `checkd(randomize_result, 1);
      `checkd(sobj.arr[sobj.idx].inner.tag, 4'h5);
      `checkd(sobj.deep[sobj.idx + 1].mid.inner.tag, 4'h6);
    end
  end

  class RandIndex;
    rand bit [1:0] c;
    rand bit [3:0] x;
    bit [1:0] a[4] = '{1, 1, 0, 0};
    constraint k {
      a[c] == 1;
      x > 0;
    }
  endclass

  class RandcIndex;
    randc bit [1:0] c;
    rand bit [3:0] x;
    bit [1:0] a[4] = '{1, 1, 0, 0};
    constraint k {
      a[c] == 1;
      x > 0;
    }
  endclass

  class Bounds;
    randc bit [2:0] c;
    bit [1:0] a[1:4] = '{1, 0, 1, 0};
    constraint k {
      c >= 1;
      c <= 4;
      a[c] == 1;
    }
  endclass

  class Descending;
    randc bit [1:0] c;
    bit [1:0] a[3:0] = '{1, 1, 0, 0};
    constraint k {a[c] == 1;}
  endclass

  class Expression;
    randc bit [1:0] c;
    bit [1:0] a[4] = '{1, 1, 0, 0};
    constraint k {a[3-c] == 1;}
  endclass

  class InnerArray;
    randc bit [1:0] c;
    bit [1:0] a[4] = '{1, 1, 0, 0};
    bit [1:0] b[4] = '{2, 3, 0, 1};
    constraint k {a[b[c]] == 1;}
  endclass

  class Depth1;
    rand bit [2:0] i1;
    bit [2:0] z[5] = '{1, 2, 3, 4, 0};
    constraint k {z[i1] == 3;}
  endclass

  class Depth2;
    rand bit [2:0] i2;
    bit [2:0] y[5] = '{4, 3, 2, 1, 0};
    bit [2:0] z[5] = '{1, 2, 3, 4, 0};
    constraint k {y[z[i2]] == 2;}
  endclass

  class Depth3;
    rand bit [2:0] i3;
    bit [2:0] x[5] = '{0, 1, 2, 3, 4};
    bit [2:0] y[5] = '{4, 3, 2, 1, 0};
    bit [2:0] z[5] = '{1, 2, 3, 4, 0};
    constraint k {x[y[z[i3]]] == 2;}
  endclass

  class RowOfState;
    randc bit [1:0] c;
    bit [1:0] a[2][4] = '{'{0, 0, 0, 0}, '{1, 1, 0, 0}};
    constraint k {a[1][c] == 1;}
  endclass

  class Holder;
    bit [1:0] a[4] = '{1, 1, 0, 0};
  endclass

  class Member;
    randc bit [1:0] c;
    Holder h = new;
    constraint k {h.a[c] == 1;}
  endclass

  class RandElement;
    randc bit [1:0] c;
    rand bit [1:0] v[2];
    bit [1:0] a[4] = '{1, 2, 1, 2};
    constraint k {a[c] == v[0];}
  endclass

  class WideElement;
    randc bit [1:0] c;
    bit [69:0] a[4] = '{70'h1, 70'h20000000000000001, 70'h0, 70'h0};
    constraint k {a[c] == 70'h1;}
  endclass

  // verilator lint_off WIDTHTRUNC
  class Index7Element15;
    randc bit [6:0] c;
    bit [14:0] a[9] = '{0, 0, 15'h5ab5, 0, 0, 15'h5ab5, 0, 0, 0};
    constraint k {a[c] == 15'h5ab5;}
  endclass

  class Index15Element7;
    rand bit [14:0] c;
    bit [6:0] a[7] = '{0, 7'h55, 0, 0, 0, 7'h55, 0};
    constraint k {a[c] == 7'h55;}
  endclass

  class Index33;
    rand bit [32:0] c;
    bit [6:0] a[5] = '{0, 0, 7'h55, 0, 0};
    constraint k {a[c] == 7'h55;}
  endclass
  // verilator lint_on WIDTHTRUNC

  class IntIndex;
    rand int c;
    bit [6:0] a[5] = '{0, 0, 7'h55, 0, 0};
    constraint k {a[c] == 7'h55;}
  endclass

  typedef bit [6:0] arr_t[5];

  class TypedefArray;
    rand bit [2:0] c;
    arr_t a = '{7'h11, 7'h55, 7'h22, 7'h55, 7'h33};
    constraint k {a[c] == 7'h55;}
  endclass

  class OutOfRange;
    randc bit [1:0] c;
    bit [1:0] a[3] = '{1, 1, 1};
    constraint k {a[c] == 0;}
  endclass

  class NarrowIndex;
    rand bit [2:0] c;
    bit [6:0] want;
    bit [6:0] a[10] = '{1, 0, 33, 0, 0, 0, 33, 0, 33, 44};
    // verilator lint_off WIDTHEXPAND
    constraint k {a[c] == want;}
    // verilator lint_on WIDTHEXPAND
  endclass

  initial begin
    // These cases index a state array, which has no solver variable to select from. They
    // run alongside the block above, so the simulation finishes one time step later.
    begin
      automatic RandIndex o = new;
      automatic int randomize_result;
      `check_calls(o, o.a[o.c] == 1);
      // The array is read at each randomize()
      o.a = '{0, 0, 1, 1};
      `check_calls(o, o.c >= 2);
      // A frozen index keeps its value, so the array only checks it
      o.c = 3;
      o.c.rand_mode(0);
      randomize_result = o.randomize();
      `checkd(randomize_result, 1);
      `checkd(o.c, 3);
      o.c = 0;
      randomize_result = o.randomize();
      `checkd(randomize_result, 0);
    end
    begin
      automatic RandcIndex o = new;
      automatic int count[4] = '{default: 0};
      // The two feasible values still cycle
      repeat (8) begin
        automatic int randomize_result = o.randomize();
        `checkd(randomize_result, 1);
        ++count[o.c];
      end
      `checkd(count[0], 4);
      `checkd(count[1], 4);
    end
    // A std::randomize() argument as the index
    begin
      automatic bit [1:0] a[4] = '{1, 1, 0, 0};
      automatic bit [1:0] c;
      repeat (16) begin
        automatic int randomize_result = std::randomize(c) with {a[c] == 1;};
        `checkd(randomize_result, 1);
        `checkd(a[c], 1);
      end
    end
    begin
      automatic Bounds o = new;
      `check_calls(o, o.a[o.c] == 1);
    end
    begin
      automatic Descending o = new;
      `check_calls(o, o.a[o.c] == 1);
    end
    begin
      automatic Expression o = new;
      `check_calls(o, o.a[3-o.c] == 1);
    end
    begin
      automatic InnerArray o = new;
      `check_calls(o, o.a[o.b[o.c]] == 1);
    end
    // Each index is itself a select by a random index, with one solution at each depth
    begin
      automatic Depth1 o1 = new;
      automatic Depth2 o2 = new;
      automatic Depth3 o3 = new;
      `check_calls(o1, o1.i1 == 2);
      `check_calls(o2, o2.i2 == 1);
      `check_calls(o3, o3.i3 == 1);
    end
    begin
      automatic RowOfState o = new;
      `check_calls(o, o.a[1][o.c] == 1);
    end
    begin
      automatic Member o = new;
      `check_calls(o, o.h.a[o.c] == 1);
    end
    begin
      automatic RandElement o = new;
      `check_calls(o, o.a[o.c] == o.v[0]);
    end
    begin
      automatic WideElement o = new;
      `check_calls(o, o.a[o.c] == 70'h1);
    end
    // An index wider than the array is cut to the bits addressing it, as for any read of a[c]
    // verilator lint_off WIDTHTRUNC
    begin
      automatic Index7Element15 o = new;
      `check_calls(o, o.a[o.c] == 15'h5ab5);
    end
    begin
      automatic Index15Element7 o = new;
      `check_calls(o, o.a[o.c] == 7'h55);
    end
    begin
      automatic Index33 o = new;
      `check_calls(o, o.a[o.c] == 7'h55);
    end
    // verilator lint_on WIDTHTRUNC
    begin
      automatic IntIndex o = new;
      `check_calls(o, o.a[o.c] == 7'h55);
    end
    begin
      automatic TypedefArray o = new;
      `check_calls(o, o.c == 1 || o.c == 3);
    end
    // Three elements: an index of 3 is out of range and reads as zero
    begin
      automatic OutOfRange o = new;
      `check_calls(o, o.c == 3);
    end
    // More elements than a 3-bit index can address: the last two are never chosen
    begin
      automatic NarrowIndex o = new;
      automatic int count[8] = '{default: 0};
      automatic int randomize_result;
      o.want = 33;
      repeat (64) begin
        randomize_result = o.randomize();
        `checkd(randomize_result, 1);
        ++count[o.c];
      end
      `checkd(count[2] + count[6], 64);
      `checkd(count[2] > 0, 1'b1);
      `checkd(count[6] > 0, 1'b1);
      o.want = 44;
      randomize_result = o.randomize();
      `checkd(randomize_result, 0);
    end
    #1;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
