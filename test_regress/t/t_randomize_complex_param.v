// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

typedef class Late;

class Page;
  rand bit [3:0] attr;
endclass

class Base #(type T = int);
  T dummy;
  Page basePage = new;
endclass

// Member of a class extending a parameterized class
class Seqr extends Base #(int);
  Page page = new;
endclass

// Parameterized class is an indirect base
class Mid extends Base #(int);
endclass
class Deep extends Mid;
  Page page = new;
endclass
class Env;
  Deep deep = new;
endclass

// Member typed by a class parameter
class Box #(type T = int);
  T item = new;
endclass

module t;
  Seqr seqr = new;
  Env env = new;
  Late late = new;
  Box #(Page) box = new;

  initial begin
    if (seqr.page.randomize() with { seqr.page.attr == 4'h1; } == 0) $stop;
    `checkh(seqr.page.attr, 4'h1);
    if (seqr.page.randomize() with { attr == 4'h2; } == 0) $stop;
    `checkh(seqr.page.attr, 4'h2);
    if (seqr.basePage.randomize() with { attr == 4'h3; } == 0) $stop;
    `checkh(seqr.basePage.attr, 4'h3);
    if (env.deep.page.randomize() with { attr == 4'h4; } == 0) $stop;
    `checkh(env.deep.page.attr, 4'h4);
    if (late.page.randomize() with { attr == 4'h5; } == 0) $stop;
    `checkh(late.page.attr, 4'h5);
    if (box.item.randomize() with { attr == 4'h6; } == 0) $stop;
    `checkh(box.item.attr, 4'h6);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule

// Declared after its use
class Late extends Base #(int);
  Page page = new;
endclass
