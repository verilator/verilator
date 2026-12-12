// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

package pkg;
  function automatic int inc(int m);
    return m + 1;
  endfunction
endpackage

class Util;
  static function int dbl(int m);
    return m * 2;
  endfunction
endclass

class Item;
  rand int x;
endclass

class Cls;
  function int add(int a, int b);
    return a + b;
  endfunction

  // Function local passed to a package function
  function int pkgFunc(int m);
    int x;
    if (std::randomize(x) with {x == pkg::inc(m);} == 0) `stop;
    return x;
  endfunction

  // Function local passed to a static method of another class
  function int otherClassFunc(int m);
    int x;
    if (std::randomize(x) with {x == Util::dbl(m);} == 0) `stop;
    return x;
  endfunction

  // Function locals passed to a method of this class
  function int methodFunc(int a, int b);
    int x;
    if (std::randomize(x) with {x == add(a, b);} == 0) `stop;
    return x;
  endfunction

  // Function local passed to a package function in randomize() of another object
  function int objFunc(int m);
    Item item = new;
    if (item.randomize() with {x == pkg::inc(m);} == 0) `stop;
    return item.x;
  endfunction
endclass

module t;
  // Function local passed to a package function, in module context
  function automatic int modFunc(int m);
    int x;
    if (std::randomize(x) with {x == pkg::inc(m);} == 0) `stop;
    return x;
  endfunction

  initial begin
    Cls c;
    c = new;
    `checkd(c.pkgFunc(3), 4);
    `checkd(c.pkgFunc(10), 11);
    `checkd(c.otherClassFunc(3), 6);
    `checkd(c.otherClassFunc(10), 20);
    `checkd(c.methodFunc(3, 4), 7);
    `checkd(c.methodFunc(10, 20), 30);
    `checkd(c.objFunc(3), 4);
    `checkd(c.objFunc(10), 11);
    `checkd(modFunc(3), 4);
    `checkd(modFunc(10), 11);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
