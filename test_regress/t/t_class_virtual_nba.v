// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Hajime Noborito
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
  bit [6:0] q_dag = 7'h15;
  bit [14:0] r_mrec_a = 15'h0456;
  bit [14:0] r_mrec_b = 15'h0789;
  bit [127:0] q_wide = 128'hdead_beef_cafe_babe_0123_4567_89ab_cdef;
  /* verilator lint_off BLKANDNBLK */
  bit [6:0] q_blk = 7'h10;
  /* verilator lint_on BLKANDNBLK */

  class Base;
    virtual function bit [6:0] get_q();
      return 7'h00;
    endfunction
    virtual function bit [127:0] get_wide();
      return 128'h0;
    endfunction
    virtual function void poke_q_blk();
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
    function bit [6:0] dag_leaf();
      return q_dag;
    endfunction
    function bit [6:0] dag_mid();
      return dag_leaf() ^ dag_leaf();
    endfunction
    function bit [6:0] dag_top();
      return dag_mid() ^ dag_leaf();
    endfunction
    function bit [14:0] get_mrec_b(int n);
      return n == 0 ? r_mrec_b : (r_mrec_b ^ get_mrec_a(n - 1));
    endfunction
    function bit [14:0] get_mrec_a(int n);
      return n == 0 ? r_mrec_a : (r_mrec_a ^ get_mrec_b(n - 1));
    endfunction
  endclass

  class Derived extends Base;
    virtual function bit [6:0] get_q();
      return q_virt;
    endfunction
    virtual function bit [127:0] get_wide();
      return q_wide;
    endfunction
    virtual function void poke_q_blk();
      q_blk = 7'h5a;
    endfunction
    virtual function bit [6:0] get_super();
      return super.get_super() + 7'h1;
    endfunction
  endclass
endpackage

module t;
  import pkg::*;

  import "DPI-C" context function int dpi_call_export();
  import "DPI-C" pure function int dpi_pure_id(input int x);
  export "DPI-C" function get_q_dpi;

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

  // Wide variable with partial NBA read via virtual method (exercises narrowCopies)
  bit [127:0] o_wide = 0;
  always @(posedge clk) begin
    q_wide[31:0] <= q_wide[31:0] + 32'h1;
    o_wide <= h.get_wide();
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

  // Repeated (DAG) calls to the same helper
  bit [6:0] o_dag = 0;
  always @(posedge clk) begin
    q_dag <= q_dag + 7'h1b;
    o_dag <= h.dag_top();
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

  // Virtual method performing a blocking write to an NBA target on the same clock edge
  bit [6:0] exp_blk = 7'h10;
  always @(posedge clk) begin
    q_blk <= q_blk + 7'h3;
    h.poke_q_blk();
    exp_blk <= exp_blk + 7'h3;
  end

  // Mutually recursive class methods (entry points, forming a multi-node SCC)
  bit [14:0] o_mrec_a = 0;
  bit [14:0] o_mrec_b = 0;
  always @(posedge clk) begin
    r_mrec_a <= r_mrec_a + 15'h0011;
    r_mrec_b <= r_mrec_b + 15'h0022;
    o_mrec_a <= h.get_mrec_a(cyc & 1);
    o_mrec_b <= h.get_mrec_b(cyc & 1);
  end

  // Context DPI import calling a DPI export that reads an NBA target (direct and via class method)
  int q_dpi = 32'h0000_0020;
  function int get_q_dpi();
    return q_dpi;
  endfunction
  class DpiCaller;
    function int call_nested(int x);
      return dpi_call_export() + dpi_pure_id(x);
    endfunction
  endclass
  DpiCaller dpi_h;
  initial dpi_h = new;
  int o_dpi = 0;
  int o_dpi_nested = 0;
  int o_pure = 0;
  always @(posedge clk) begin
    q_dpi <= q_dpi + 32'h7;
    o_dpi <= dpi_call_export();
    o_dpi_nested <= dpi_h.call_nested(cyc);
    o_pure <= dpi_pure_id(cyc);
  end

  always @(negedge clk) begin
    if (cyc > 0) begin
      `checkh(o_virt, q_virt - 7'h13);
      `checkh(o_wide, {q_wide[127:32], q_wide[31:0] - 32'h1});
      `checkh(o_nonvirt, q_nonvirt - 7'h15);
      `checkh(o_static, q_static - 7'h17);
      `checkh(o_super, q_super - 7'h19 + 7'h1);
      `checkh(o_dag, q_dag - 7'h1b);
      `checkh(q_blk, exp_blk);
      `checkh(o_rec, r_rec - 15'h0123);
      if (((cyc - 1) & 1) != 0) begin
        `checkh(o_mrec_a, (r_mrec_a - 15'h0011) ^ (r_mrec_b - 15'h0022));
        `checkh(o_mrec_b, (r_mrec_b - 15'h0022) ^ (r_mrec_a - 15'h0011));
      end else begin
        `checkh(o_mrec_a, r_mrec_a - 15'h0011);
        `checkh(o_mrec_b, r_mrec_b - 15'h0022);
      end
      `checkh(o_dpi, q_dpi - 32'h7);
      `checkh(o_dpi_nested, (q_dpi - 32'h7) + (cyc - 1));
      `checkh(o_pure, cyc - 1);
    end
    if (cyc == 8) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
