// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Aviral Garg
// SPDX-License-Identifier: CC0-1.0

// $bits() of an interface array port reads the width of the interface connected
// to that port.  Every instance below is connected to a different width, so a
// port that reports another instance's width fails.  The interface's own default
// width is never an expected value, so falling back to it is not mistaken for
// success.  The generate conditions check the width during elaboration and the
// initial blocks check the same widths afterwards.

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface Bus #(parameter int WIDTH = 31);
  logic [WIDTH-1:0] data;
  modport mp(input data);
endinterface

module OneDim #(parameter int EXP = 0) (Bus ports[2]);
  for (genvar i = 0; i < 2; i++) begin : gen_elab
    if ($bits(ports[i].data) != EXP) begin : gen_fail
      $error("one-dimensional port: $bits(ports[%0d].data) must be %0d", i, EXP);
    end
  end
  initial begin
    `checkd($bits(ports[0].data), EXP);
    `checkd($bits(ports[1].data), EXP);
  end
endmodule

module RangeDim #(parameter int EXP = 0) (Bus ports[3:1]);
  for (genvar i = 1; i <= 3; i++) begin : gen_elab
    if ($bits(ports[i].data) != EXP) begin : gen_fail
      $error("descending port range: $bits(ports[%0d].data) must be %0d", i, EXP);
    end
  end
  initial begin
    `checkd($bits(ports[3].data), EXP);
    `checkd($bits(ports[1].data), EXP);
  end
endmodule

module TwoDim #(parameter int EXP = 0) (Bus ports[3:1][0:2]);
  for (genvar i = 1; i <= 3; i++) begin : gen_i
    for (genvar j = 0; j <= 2; j++) begin : gen_j
      if ($bits(ports[i][j].data) != EXP) begin : gen_fail
        $error("two-dimensional port: $bits(ports[%0d][%0d].data) must be %0d", i, j, EXP);
      end
    end
  end
  initial begin
    `checkd($bits(ports[3][0].data), EXP);
    `checkd($bits(ports[1][2].data), EXP);
  end
endmodule

module GenericDim #(parameter int EXP = 0) (interface ports[2]);
  for (genvar i = 0; i < 2; i++) begin : gen_elab
    if ($bits(ports[i].data) != EXP) begin : gen_fail
      $error("generic interface port: $bits(ports[%0d].data) must be %0d", i, EXP);
    end
  end
  initial begin
    `checkd($bits(ports[0].data), EXP);
    `checkd($bits(ports[1].data), EXP);
  end
endmodule

module ModportDim #(parameter int EXP = 0) (Bus.mp ports[2]);
  for (genvar i = 0; i < 2; i++) begin : gen_elab
    if ($bits(ports[i].data) != EXP) begin : gen_fail
      $error("modport port: $bits(ports[%0d].data) must be %0d", i, EXP);
    end
  end
  initial begin
    `checkd($bits(ports[0].data), EXP);
    `checkd($bits(ports[1].data), EXP);
  end
endmodule

// A scalar interface port has always reported the connected width; keep it so.
module Scalar #(parameter int EXP = 0) (Bus port);
  if ($bits(port.data) != EXP) begin : gen_fail
    $error("scalar port: $bits(port.data) must be %0d", EXP);
  end
  initial `checkd($bits(port.data), EXP);
endmodule

module t;
  Bus #(.WIDTH(7)) buses7[2] ();
  Bus #(.WIDTH(15)) buses15[2] ();
  Bus #(.WIDTH(33)) buses33[3:1] ();
  Bus #(.WIDTH(65)) buses65[3:1][0:2] ();
  Bus #(.WIDTH(95)) bus95 ();
  Bus #(.WIDTH(33)) busesGeneric[2] ();
  Bus #(.WIDTH(15)) busesModport[2] ();

  OneDim #(.EXP(7)) one7 (.ports(buses7));
  OneDim #(.EXP(15)) one15 (.ports(buses15));
  RangeDim #(.EXP(33)) rng (.ports(buses33));
  TwoDim #(.EXP(65)) two (.ports(buses65));
  GenericDim #(.EXP(33)) gen (.ports(busesGeneric));
  ModportDim #(.EXP(15)) mport (.ports(busesModport));
  Scalar #(.EXP(95)) scl (.port(bus95));

  initial begin
    `checkd($bits(buses7[0].data), 7);
    `checkd($bits(buses15[1].data), 15);
    `checkd($bits(buses33[3].data), 33);
    `checkd($bits(buses65[1][2].data), 65);
    `checkd($bits(bus95.data), 95);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
