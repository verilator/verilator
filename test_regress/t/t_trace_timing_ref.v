// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

`define STRINGIFY(x) `"x`"

// Test: Reference passed on through a second task
module bfm (
    output logic tx
);
  task automatic tx_bit(ref logic line, input bit b);
    /*verilator no_inline_task*/
    line = b;
    #10;
  endtask
  task automatic tx_byte(ref logic line, input byte d);
    /*verilator no_inline_task*/
    for (int i = 0; i < 8; i++) tx_bit(line, d[i]);
  endtask
  task send(input byte d);
    tx_byte(tx, d);
  endtask
  initial begin
    tx = 1'b1;
    #10;
    send(8'h55);
    send(8'hA5);
  end
endmodule

// Test: Recursive task exchanging its references
module recursive;
  logic [6:0] a = 0;
  logic [6:0] b = 0;
  task automatic count(ref logic [6:0] x, ref logic [6:0] y, input int n);
    #10 x = 7'(n);
    if (n < 6) count(y, x, n + 1);
  endtask
  initial count(a, b, 1);
endmodule

// Test: Tasks all calling each other with the same reference
module mutual;
  logic [7:0] pos = 0;
  task automatic t0(ref logic [7:0] pos, input int n);
    /*verilator no_inline_task*/
    #10 pos = 8'(n);
    if (n > 1) t1(pos, n - 1);
    if (n < 0) begin
      t2(pos, n);
      t3(pos, n);
      t4(pos, n);
      t5(pos, n);
    end
  endtask
  task automatic t1(ref logic [7:0] pos, input int n);
    /*verilator no_inline_task*/
    #10 pos = 8'(n);
    if (n > 1) t2(pos, n - 1);
    if (n < 0) begin
      t0(pos, n);
      t3(pos, n);
      t4(pos, n);
      t5(pos, n);
    end
  endtask
  task automatic t2(ref logic [7:0] pos, input int n);
    /*verilator no_inline_task*/
    #10 pos = 8'(n);
    if (n > 1) t3(pos, n - 1);
    if (n < 0) begin
      t0(pos, n);
      t1(pos, n);
      t4(pos, n);
      t5(pos, n);
    end
  endtask
  task automatic t3(ref logic [7:0] pos, input int n);
    /*verilator no_inline_task*/
    #10 pos = 8'(n);
    if (n > 1) t4(pos, n - 1);
    if (n < 0) begin
      t0(pos, n);
      t1(pos, n);
      t2(pos, n);
      t5(pos, n);
    end
  endtask
  task automatic t4(ref logic [7:0] pos, input int n);
    /*verilator no_inline_task*/
    #10 pos = 8'(n);
    if (n > 1) t5(pos, n - 1);
    if (n < 0) begin
      t0(pos, n);
      t1(pos, n);
      t2(pos, n);
      t3(pos, n);
    end
  endtask
  task automatic t5(ref logic [7:0] pos, input int n);
    /*verilator no_inline_task*/
    #10 pos = 8'(n);
    if (n > 1) t0(pos, n - 1);
    if (n < 0) begin
      t1(pos, n);
      t2(pos, n);
      t3(pos, n);
      t4(pos, n);
    end
  endtask
  initial t0(pos, 8);
endmodule

// Test: Reference to a virtual interface member, in a virtual method without delays in the base
interface Ifc;
  logic [32:0] data = 0;
endinterface

class Base;
  virtual task drive(ref logic [32:0] data);
  endtask
endclass

class Derived extends Base;
  virtual task drive(ref logic [32:0] data);
    for (int i = 1; i < 6; i++) #10 data = {33{i[0]}};
  endtask
endclass

module virtuals;
  Ifc ifc ();
  virtual Ifc vif;
  Base basep;
  Derived derivedp;
  initial begin
    vif = ifc;
    derivedp = new;
    basep = derivedp;
    basep.drive(vif.data);
  end
endmodule

// Test: Reference to an array element, written in a fork
module element;
  logic [4:0] arr[3];
  int index = 0;
  task automatic drive(ref logic [4:0] data);
    /*verilator no_inline_task*/
    fork
      for (int i = 1; i < 6; i++) #10 data = 5'(i);
      #20;
    join
  endtask
  initial begin
    for (int i = 0; i < 3; i++) arr[i] = 0;
    #5 index = 1;
    drive(arr[index]);
  end
endmodule

module t;
  logic tx;
  bfm u_bfm (.tx);
  recursive u_recursive ();
  mutual u_mutual ();
  virtuals u_virtuals ();
  element u_element ();

  initial begin
    $dumpfile(`STRINGIFY(`TEST_DUMPFILE));
    $dumpvars;
    #200;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
