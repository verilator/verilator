// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2024 Antmicro Ltd
// SPDX-License-Identifier: CC0-1.0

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
// verilog_format: on

class Foo;
  rand int q[$];
  rand int q2[$][$];
  int x = 1;
  constraint c {
    q.size() == 15;
    q2.size() == 10;
  }
endclass

class Bar;
  rand int q[$];
  rand int min_size;
  rand int q2[$];
  constraint c {
    min_size > 2;
    q.size() >= min_size;
    q.size() < 10;
  };
  constraint c2 {
    q2.size() < 7;
  }
endclass

class Baz;
  rand Foo foo_arr[];
  constraint c_foo {
    foo_arr.size == 7;
  }
endclass

class Bounded;
  rand int q[$:4];
  constraint c {q.size() <= 10;}
endclass

class InlineBounded;
  rand int q[$:4];
endclass

class TwoSiteBounded;
  rand int q[$:4];
endclass

class UnusedBounded;
  rand int q[$:4];
  constraint c {q.size() <= 4;}
endclass

typedef int bq_t[$:2];

class TypedefBounded;
  rand bq_t q;
endclass

module t;
  initial begin
    repeat (20) begin
      automatic Foo foo = new;
      automatic Bar bar = new;
      automatic Baz baz = new;
      automatic Bounded bounded = new;
      automatic InlineBounded inline_bounded = new;
      automatic TwoSiteBounded two_site_bounded = new;
      automatic TypedefBounded typedef_bounded = new;
      automatic UnusedBounded unused_bounded = new;
      automatic int randomize_result;

      randomize_result = foo.randomize();
      `checkd(randomize_result, 1);
      `checkd(foo.q.size(), 15);
      `checkd(foo.q2.size(), 10);

      `check_rand(bar, bar.q.size(), bar.q.size() > 2 && bar.q.size() < 10);
      `check_rand(bar, bar.q2.size(), bar.q2.size() < 7);

      baz.foo_arr = new[4];
      for (int i = 0; i < 4; i++) baz.foo_arr[i] = new;
      baz.foo_arr[2].x = 2;
      randomize_result = baz.randomize();
      `checkd(randomize_result, 1);

      `checkd(baz.foo_arr.size(), 7);
      for (int i = 0; i < 4; i++) `checkd(baz.foo_arr[i] != null, 1'b1);
      for (int i = 4; i < 7; i++) `checkd(baz.foo_arr[i] == null, 1'b1);
      `checkd(baz.foo_arr[2].x, 2);
      `check_rand(baz, baz.foo_arr[1].q[5], 1'b1);

      randomize_result = bounded.randomize() with {q.size() == 5;};
      `checkd(randomize_result, 1);
      `checkd(bounded.q.size(), 5);

      randomize_result = bounded.randomize() with {q.size() == 6;};
      `checkd(randomize_result, 0);
      `checkd(bounded.q.size(), 5);

      bounded.c.constraint_mode(0);
      randomize_result = bounded.randomize() with {q.size() == 6;};
      `checkd(randomize_result, 0);
      `checkd(bounded.q.size(), 5);

      // Without a with-block, only the class-level bound limits the size
      repeat (10) begin
        randomize_result = bounded.randomize();
        `checkd(randomize_result, 1);
        `checkd(bounded.q.size() <= 5, 1'b1);
      end

      // Never randomized, but its constraint must still compile
      `checkd(unused_bounded.q.size(), 0);

      randomize_result = two_site_bounded.randomize() with {q.size() == 5;};
      `checkd(randomize_result, 1);
      `checkd(two_site_bounded.q.size(), 5);

      for (int requested_size = 4; requested_size <= 6; requested_size += 2) begin
        randomize_result
            = two_site_bounded.randomize() with {q.size() == local::requested_size;};
        `checkd(randomize_result != 0, requested_size == 4);
        `checkd(two_site_bounded.q.size(), 4);
      end

      for (int requested_size = 6; requested_size >= 5; requested_size--) begin
        randomize_result
            = inline_bounded.randomize() with {q.size() == local::requested_size;};
        `checkd(randomize_result != 0, requested_size == 5);
        if (randomize_result != 0) `checkd(inline_bounded.q.size(), requested_size);
      end

      for (int requested_size = 4; requested_size >= 3; requested_size--) begin
        randomize_result
            = typedef_bounded.randomize() with {q.size() == local::requested_size;};
        `checkd(randomize_result != 0, requested_size == 3);
        if (randomize_result != 0) `checkd(typedef_bounded.q.size(), requested_size);
      end
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
