// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Gengyang Xu
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// A function called on a clock edge reads a variable written with a non-blocking assignment on
// the same edge: it reads the value from before the edge (IEEE 1800-2023 10.4.2).

package pkg;
  bit [6:0] q_virt = 7'h11;
  bit [6:0] q_nonvirt = 7'h12;
  bit [6:0] q_static = 7'h13;
  bit [6:0] q_super = 7'h14;

  class Base;
    virtual function bit [6:0] get_q();
      return 7'h00;
    endfunction
    function bit [6:0] get_nonvirt();
      return q_nonvirt;
    endfunction
    static function bit [6:0] get_static();
      return q_static;
    endfunction
    virtual function bit [6:0] get_super();
      return q_super;
    endfunction
  endclass

  class Derived extends Base;
    virtual function bit [6:0] get_q();
      return q_virt;
    endfunction
    virtual function bit [6:0] get_super();
      return super.get_super() + 7'h1;
    endfunction
  endclass
endpackage

module t;
  import pkg::*;

  logic clk = 0;
  initial forever #5 clk = ~clk;
  int cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;

  Base h;
  initial begin
    automatic Derived d = new;
    h = d;
  end

  // Virtual method of the derived class, called through a base class handle
  bit [6:0] o_virt = 0;
  always @(posedge clk) begin
    q_virt <= q_virt + 7'h13;
    o_virt <= h.get_q();
  end

  // Non-virtual method
  bit [6:0] o_nonvirt = 0;
  always @(posedge clk) begin
    q_nonvirt <= q_nonvirt + 7'h15;
    o_nonvirt <= h.get_nonvirt();
  end

  // Static method
  bit [6:0] o_static = 0;
  always @(posedge clk) begin
    q_static <= q_static + 7'h17;
    o_static <= Base::get_static();
  end

  // Overriding method that calls the overridden one
  bit [6:0] o_super = 0;
  always @(posedge clk) begin
    q_super <= q_super + 7'h19;
    o_super <= h.get_super();
  end

  // Recursive function
  bit [14:0] r_rec = 15'h1234;
  function automatic bit [14:0] get_rec(int n);
    return n == 0 ? r_rec : get_rec(n - 1);
  endfunction
  bit [14:0] o_rec = 0;
  always @(posedge clk) begin
    r_rec <= r_rec + 15'h0123;
    o_rec <= get_rec(cyc % 3);
  end

  always @(negedge clk) begin
    if (cyc > 0) begin
      `checkh(o_virt, q_virt - 7'h13);
      `checkh(o_nonvirt, q_nonvirt - 7'h15);
      `checkh(o_static, q_static - 7'h17);
      `checkh(o_super, q_super - 7'h19 + 7'h1);
      `checkh(o_rec, r_rec - 15'h0123);
    end
    if (cyc == 8) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
