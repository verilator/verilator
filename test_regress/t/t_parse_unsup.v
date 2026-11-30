// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

interface ifc;
  logic a;
  extern task tk();
  extern forkjoin task tk2();
  modport m(input .x());
endinterface

module t (
    input clk
);
  class C;
    rand int x;
    constraint c {x dist {default :/ 1};}
  endclass

  clocking cb @(posedge clk);
    property p;
      1;
    endproperty
  endclocking

  property p(local input int a);
    a == 1;
  endproperty
  property p2(local int a);
    a == 1;
  endproperty

  wire a, b, c, d;
  rtran (a, b);
  rcmos (a, b, c, d);
  tranif0 (a, b, c);
  cmos (a, b, c, d);

  int arr[4];
  int x;
  initial begin
    {>>{arr with [1]}} = x;
    {>>{arr with [1:2]}} = x;
    {>>{arr with [1+:2]}} = x;
    {>>{arr with [3-:2]}} = x;
    x = repeat (2) @(posedge clk) 1;
  end

  ifc i ();
endmodule
