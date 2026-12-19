// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);

`define check_rand(cl, field, constr, cond) \
begin \
   automatic longint prev_result; \
   automatic int ok = 0; \
   if (!bit'(cl.randomize() with { constr; })) `stop; \
   prev_result = longint'(field); \
   if (!(cond)) `stop; \
   repeat (10) begin \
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

class Boo;
  function new();
    boo = 6;
  endfunction

  int unsigned boo;
endclass

class Foo extends Boo;
  rand int unsigned a;
  rand int unsigned b;
  int x;

  function new(int x);
    this.x = x;
  endfunction

  constraint constr1_c { b < x; }
  function bit test_this_randomize;
    return this.randomize() with { a <= boo; } == 1;
  endfunction
endclass

// Current AstWith representation makes VARs of caller indistinguishable from VARs of randomized
// object if both the caller and callee are the same module, but different instances.
// That's why for the purpose of this test, the caller derives a different class
class Bar extends Boo;
  // Give the local variables a different scope by defining the functino under Bar
  static function bit test_local_constrdep(Foo foo, int c);
    return foo.randomize() with { a <= c; a > 1; x % a == 0; } == 1;
  endfunction

  function bit test_capture_of_callers_derived_var(Foo foo);
    boo = 4;
    foo.a = 3;
    return (foo.randomize() with { a == local::boo; } == 1) && (foo.a == 4);
  endfunction

  static function bit test_capture_of_callees_derived_var(Foo foo);
    foo.a = 5;
    return (foo.randomize() with { a == boo; } == 1) && (foo.a == 6);
  endfunction

  static function bit test_capture_of_local_qualifier(Foo foo);
    foo.a = 5;
    return (foo.randomize() with { a == boo; } == 1) && (foo.a == 6);
  endfunction
endclass

class Baz;
  rand int v;
endclass

class Baz2;
  rand int v;
  function bit test_this_randomize;
    return this.randomize() with { v == 5; } == 1;
  endfunction
  function bit test_randomize_noparen;
    return this.randomize with { v == 6; } == 1 && v == 6;
  endfunction
endclass

module submodule();
  int sub_var = 7;
endmodule

function automatic int return_2();
  return 2;
endfunction

class Cls;
  rand int a;
  rand int b;
endclass

class Cls2 extends Cls;
  rand int c;
endclass

class StaticQueueOwner;
  protected static int values[$];
endclass

class StaticCaller extends StaticQueueOwner;
  static int limit;

  function void check(Cls target, int bound, int count);
    limit = bound;
    values.delete();
    repeat (count) values.push_back(bound);
    `check_rand(target, target.a, a >= limit - 3 && a < limit,
                target.a inside {[bound - 3 : bound - 1]});
    `check_rand(target, target.b, b >= values.size() - 3 && b < values.size(),
                (target.b inside {[count - 3 : count - 1]}) && values[target.b] == bound);
  endfunction
endclass

// Static rand members of the randomized class, named in a with block
class WithStatic;
  static rand bit [6:0] ws;
  rand bit [6:0] wx;
endclass

class WithStaticOnly;
  static rand bit [6:0] wo;
endclass

class NoParen;
  int a = 4;  // Not rand, so constraints only read it
  rand int b;
endclass

module mwith ();
  submodule sub1 ();
  submodule sub2 ();

  function automatic int return_3();
    return 3;
  endfunction

  initial begin
    automatic int c = 30;
    automatic Foo foo = new(c);
    automatic Baz baz = new;
    typedef Baz baz_t;
    automatic baz_t baz1 = new;
    automatic Baz2 baz2 = new;
    automatic Bar bar = new;
    automatic Cls2 cls2 = new;
    automatic Cls cls = cls2;

    $display("foo.x = %d", foo.x);
    $display("-----------------");

    repeat (20) begin
      if (Bar::test_local_constrdep(foo, 5)) begin
        $display("foo.a = %d", foo.a);
        $display("foo.b = %d", foo.b);
        $display("-----------------");

        if (!(foo.a inside {2, 3, 5})) $stop;
        if (foo.b >= foo.x) $stop;
        if (foo.a > c) $stop;
        if (foo.a <= 1) $stop;

        sub1.sub_var = foo.a;
      end
      else $display("Failed to randomize foo with inline constraints");
    end

    if (cls.randomize() with {b == 1;} != 1) $stop;
    if (cls.b != 1) $stop;
    `check_rand(cls2, cls2.a, 1'b1, 1'b1);
    `check_rand(cls2, cls2.c, 1'b1, 1'b1);

    // Check randomize as a task
    // verilator lint_off IGNOREDRETURN
    cls.randomize() with {b == 2;};
    // verilator lint_on IGNOREDRETURN
    if (cls.b != 2) $stop;

    // Check capture of a static variable
    if (foo.randomize() with {a > sub1.sub_var;} != 1) $stop;
    // Check reference to a function
    if (foo.randomize() with {a > return_2();} != 1) $stop;
    // Check randomization of class with no constraints
    if (baz.randomize() with {v inside {[2 : 10]};} != 1) $stop;
    if (baz1.randomize() with {v inside {[2 : 10]};} != 1) $stop;
    // Check randomization with captured non-static variable from different AstNodeModule
    if (!bar.test_capture_of_callers_derived_var(foo)) $stop;
    // Check randomization with non-captured non-static variable from different AstNodeModule
    if (!Bar::test_capture_of_callees_derived_var(foo)) $stop;
    // Check this.randomize()
    if (!foo.test_this_randomize()) $stop;
    // Check this.randomize() with no constraints
    if (!baz2.test_this_randomize()) $stop;

    // Check randomize with a constraint block and no argument parentheses
    begin
      automatic NoParen np = new;
      automatic int a = 7;  // Same name as a member of NoParen
      int randomize_result;
      bit test_result;
      randomize_result = np.randomize with {b == a;};
      `checkd(randomize_result, 1);
      `checkd(np.b, 4);  // Unrestricted: 'a' is the member
      randomize_result = np.randomize with (b) {b == a;};
      `checkd(randomize_result, 1);
      `checkd(np.b, 7);  // Restricted: 'a' is the caller's variable
      randomize_result = np.randomize with () {np.b == a + 1;};
      `checkd(randomize_result, 1);
      `checkd(np.b, 8);
      np.randomize with {b == 9;};
      `checkd(np.b, 9);
      np.randomize with (b) {b == a + 3;};
      `checkd(np.b, 10);
      void'(np.randomize with (b) {b == a + 4;});
      `checkd(np.b, 11);
      test_result = baz2.test_randomize_noparen();
      `checkd(test_result, 1'b1);
    end

    begin
      automatic StaticCaller caller = new;
      automatic Cls target = new;
      caller.check(target, 43, 7);
      caller.check(target, -17, 3);
    end

    // Check a with block that constrains static rand members of the randomized class
    begin
      automatic WithStatic st = new;
      automatic WithStaticOnly so = new;
      automatic int ok;
      ok = st.randomize() with {ws == 7'd4;};
      `checkd(ok, 1);
      `checkd(WithStatic::ws, 7'd4);
      st.ws.rand_mode(1);
      st.wx.rand_mode(0);
      ok = st.randomize() with {ws == 7'd5;};
      `checkd(ok, 1);
      `checkd(WithStatic::ws, 7'd5);
      so.wo.rand_mode(1);
      ok = so.randomize() with {wo == 7'd6;};
      `checkd(ok, 1);
      `checkd(WithStaticOnly::wo, 7'd6);
    end

    $write("*-* All Finished *-*\n");
    $finish();
  end
endmodule
