// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Antmicro Ltd
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Foo;
  int x;
  function new;
    this.x = 10;
  endfunction
endclass

class Bar extends Foo;
  function new;
    super.new;
  endfunction
endclass

class BarUnusedArg extends Foo;
  function new(int a);
    super.new;
  endfunction
endclass

class FooArg;
  int x;
  function new(int a);
    this.x = a;
  endfunction
endclass

class BarArg extends FooArg;
  function new(int a);
    super.new(a);
  endfunction
endclass

class BarArgWithReturnInIf extends FooArg;
  function new(int a);
    super.new(a);
    if (a < 10) begin
      return;
    end
    this.x = 20;
  endfunction
endclass

class BarExpr extends FooArg;
  function new(int a, string b);
    super.new(a + b.len());
  endfunction
endclass

class Foo2Args;
  int x;
  function new(int a, int b);
    this.x = a + b;
  endfunction
endclass

class Bar2Args extends Foo2Args;
  function new(int a, int b);
    super.new(a, b);
  endfunction
endclass

class OptArgInNew;
  int x;
  function new(int y = 1);
    x = y;
  endfunction
endclass

class NoNew extends OptArgInNew;
endclass

class NewWithoutSuper extends OptArgInNew;
  function new;
  endfunction
endclass

class OptArgInNewParam #(
    parameter int P = 1
);
  int x;
  function new(int y = 1);
    x = y;
  endfunction
endclass

class NoNewParam #(
    parameter int R
) extends OptArgInNewParam #(R);
endclass

class NewWithoutSuperParam #(
    parameter int R
) extends OptArgInNewParam #();
  function new;
  endfunction
endclass

// Members written by a virtual method the base constructor calls
class CfgBase;
  function new;
    set_cfg();
  endfunction
  virtual function void set_cfg();
  endfunction
endclass

class CfgSuper extends CfgBase;
  bit flag;
  bit [127:0] wide;
  int arr[2];
  int init = 5;  // IEEE 1800-2023 8.7: set after super.new
  function new;
    super.new;
  endfunction
  virtual function void set_cfg();
    flag = 1'b1;
    wide = {64'h1, 64'h2};
    arr[1] = 3;
    init = 7;
  endfunction
endclass

class CfgNoNew extends CfgBase;
  bit flag;
  virtual function void set_cfg();
    flag = 1'b1;
  endfunction
endclass

module t;

  class FooInModule;
    int x;
    function new;
      this.x = 15;
    endfunction
  endclass

  class BarInModule extends FooInModule;
    function new;
      super.new;
    endfunction
  endclass

  Bar bar;
  BarInModule barInModule;
  BarUnusedArg barUnusedArg;
  BarArg barArg;
  BarExpr barExpr;
  Bar2Args bar2Args;
  NoNew noNew;
  NewWithoutSuper newWithoutSuper;
  NoNewParam #(2) noNewParam;
  NewWithoutSuperParam #(1) newWithoutSuperParam;
  BarArgWithReturnInIf barIf1, barIf10;
  CfgSuper cfgSuper;
  CfgNoNew cfgNoNew;

  initial begin
    bar = new;
    `checkh(bar.x, 10);
    barInModule = new;
    `checkh(barInModule.x, 15);
    barUnusedArg = new(2);
    `checkh(barUnusedArg.x, 10);
    barArg = new(2);
    `checkh(barArg.x, 2);
    barExpr = new(7, "ABCDEFGHI");
    `checkh(barExpr.x, 16);
    bar2Args = new(2, 12);
    `checkh(bar2Args.x, 14);
    noNew = new;
    `checkh(noNew.x, 1);
    newWithoutSuper = new;
    `checkh(newWithoutSuper.x, 1);
    noNewParam = new;
    `checkh(noNewParam.x, 1);
    newWithoutSuperParam = new;
    `checkh(newWithoutSuperParam.x, 1);
    barIf1 = new(1);
    `checkh(barIf1.x, 1);
    barIf10 = new(10);
    `checkh(barIf10.x, 20);
    cfgSuper = new;
    `checkh(cfgSuper.flag, 1'b1);
    `checkh(cfgSuper.wide, {64'h1, 64'h2});
    `checkh(cfgSuper.arr[1], 3);
    `checkh(cfgSuper.init, 5);
    cfgNoNew = new;
    `checkh(cfgNoNew.flag, 1'b1);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
