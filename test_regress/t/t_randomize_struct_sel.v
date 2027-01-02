// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

typedef struct {int x;} struct_t;

// verilog_format: off
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: got=%0d exp=%0d\n", `__FILE__, `__LINE__, (gotv), (expv)); $stop; end while (0);
// verilog_format: on

typedef struct {rand bit [7:0] y;} inner_t;
typedef struct {
  rand bit [7:0] x;
  rand inner_t in;
  rand bit [7:0] a[2];
} outer_t;

class GatedStruct;
  rand outer_t s;
  rand bit [7:0] z;
  constraint c {
    s.x == 8'd5;
    s.in.y == 8'd20;
    z == s.a[1];
  }
endclass

class ConstrClass;
  struct_t obj;
  rand int rand_int;
  constraint addr_c {rand_int == obj.x;}
endclass

module t;
  ConstrClass o;
  initial begin
    automatic GatedStruct g = new;
    int randomize_result;
    g.s.x = 8'd5;
    g.s.in.y = 8'd20;
    g.s.a[1] = 8'd29;
    g.s.rand_mode(0);
    randomize_result = g.randomize();
    `checkd(randomize_result, 1);
    `checkd(g.z, 8'd29);
    `checkd(g.s.x, 8'd5);
    `checkd(g.s.in.y, 8'd20);
    g.s.in.y = 8'd0;
    randomize_result = g.randomize();
    `checkd(randomize_result, 0);
    `checkd(g.s.in.y, 8'd0);
    g.s.rand_mode(1);
    randomize_result = g.randomize();
    `checkd(randomize_result, 1);
    `checkd(g.s.in.y, 8'd20);
    `checkd(g.z, g.s.a[1]);
    g.s.a[1] = 8'd41;
    randomize_result = g.randomize(z);
    `checkd(randomize_result, 1);
    `checkd(g.z, 8'd41);
    `checkd(g.s.a[1], 8'd41);

    o = new;
    o.obj.x = 42;
    if (o.randomize() == 0) begin
      $display("Randomization failed");
      $stop;
    end
    else if (o.obj.x != o.rand_int) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
