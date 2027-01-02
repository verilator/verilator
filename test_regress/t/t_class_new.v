// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2020 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class ClsNoArg;
  const int imembera;  // Ok for new() to assign to a const
  function new();
    int other = other_func();
    imembera = 5;
    if (other != 6) $stop;
  endfunction : new
  class InnerNoArg;
    const int imembera;
    function new();
      int other = other_func();
      imembera = 5;
      if (other != 6) $stop;
    endfunction
    function int other_func();
      return 6;
    endfunction
  endclass
  function int other_func();
    return 6;
  endfunction
endclass

class ClsArg;
  int imembera;
  function new(int i);
    imembera = i + 1;
  endfunction
  function int geta;
    return imembera;
  endfunction
  static function ClsArg create6;
    ClsArg obj;
    obj = new(6 - 1);
    return obj;
  endfunction
endclass

class Cls2Arg;
  int imembera;
  int imemberb;
  function new(int i, int j);
    imembera = i + 1;
    imemberb = j + 2;
  endfunction

  function Cls2Arg clone();
    Cls2Arg ret;
    ret = new(imembera, imemberb);
    return ret;
  endfunction
endclass

class ClsCopyBase;
  function new(output int previous, inout int count);
    previous = count;
    count += 3;
  endfunction
endclass

class ClsCopyOut extends ClsCopyBase;
  int seen;
  function new(ref int calls, output int previous, inout int count);
    super.new(previous, count);
    calls++;
    seen = previous;
  endfunction
endclass

module t;
  initial begin
    ClsNoArg c1;
    ClsArg c2;
    Cls2Arg c3;
    Cls2Arg c4;
    automatic ClsNoArg::InnerNoArg c5 = new;

    c1 = new;
    if (c1.imembera != 5) $stop;

    c2 = new(3 - 1);
    if (c2.imembera != 3) $stop;
    if (c2.geta() != 3) $stop;

    c2 = ClsArg::create6();
    if (c2.imembera != 6) $stop;
    if (c2.geta() != 6) $stop;

    c3 = new(4, 5);
    if (c3.imembera != 5) $stop;
    if (c3.imemberb != 7) $stop;

    c4 = c3.clone();
    if (c4.imembera != 6) $stop;
    if (c4.imemberb != 9) $stop;

    c5 = new;
    if (c5.imembera != 5) $stop;

    // Copy in before new, then copy both results back after each construction.
    begin
      automatic int calls = 0;
      automatic int count = 5;
      automatic int previous = -1;
      ClsCopyOut obj;
      for (int i = 0; i < 2; i++) begin
        obj = new(calls, previous, count);
        `checkd(calls, i + 1);
        `checkd(obj.seen, 5 + 3 * i);
        `checkd(previous, obj.seen);
        `checkd(count, previous + 3);
      end
    end

    // Copy only the low four bits of the int output back to the caller.
    begin
      automatic int count = 300;
      bit [3:0] previous;
      ClsCopyBase obj;
      // verilator lint_off WIDTHEXPAND
      obj = new(previous, count);
      // verilator lint_on WIDTHEXPAND
      `checkd(previous, 4'd12);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
