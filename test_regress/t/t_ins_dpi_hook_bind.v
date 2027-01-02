// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Binding and callbacks: bound paths that match nothing, callbacks shared by targets of
// different types, and targets whose generated names could clash. While 20 <= $time < 50
// (the clock edges at 25, 35 and 45), every read of a bound target sees its value XOR the
// mask of its slot.

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

package pkg;
  function automatic bit active();
    return $time >= 20 && $time < 50;
  endfunction
endpackage

typedef struct packed {
  logic [3:0] hi;
  logic [3:0] lo;
} nib_t;
typedef enum logic [7:0] {
  E0 = 8'h00,
  E1 = 8'h11
} e8_t;
typedef enum int {
  I0 = 0,
  I1 = 1
} ei_t;

module sub (
    input logic [7:0] i,
    output logic [7:0] o
);
  logic [7:0] v;
  assign v = i + 8'h01;
  assign o = v;
endmodule

module holder #(
    parameter type T = logic [7:0],
    parameter int BASE = 0
) (
    input logic clk,
    input int cyc,
    output T q
);
  T t;
  always @(posedge clk) t <= T'(BASE + cyc);
  assign q = t;
endmodule

module t;
  import pkg::*;

  logic clk = 0;
  int cyc = 0;

  always #5 clk = ~clk;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 7) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  // Test: bound paths that match no instance (s9.v) or no variable (s2.vv) leave the targets
  // (s1.v, s2.v) inactive, and are reported at time zero
  logic [7:0] bi = 8'h30;
  logic [7:0] o1, o2;
  sub s1 (
      .i(bi),
      .o(o1)
  );
  sub s2 (
      .i(bi),
      .o(o2)
  );
  always @(posedge clk) begin
    `checkh(o1, bi + 8'h01);
    `checkh(o2, bi + 8'h01);
    bi <= bi + 8'h07;
  end

  // Test: callbacks shared by targets of one width and kind but different types: a vector, a
  // packed struct and an enum (cb8), and an int and an int enum (cb_int)
  logic [7:0] v;
  nib_t s;
  e8_t e;
  int i;
  ei_t ie;
  holder #(
      .T(logic [7:0]),
      .BASE('h20)
  ) u_v (
      .clk(clk),
      .cyc(cyc),
      .q(v)
  );
  holder #(
      .T(nib_t),
      .BASE('h40)
  ) u_s (
      .clk(clk),
      .cyc(cyc),
      .q(s)
  );
  holder #(
      .T(e8_t),
      .BASE('h60)
  ) u_e (
      .clk(clk),
      .cyc(cyc),
      .q(e)
  );
  holder #(
      .T(int),
      .BASE('h100)
  ) u_i (
      .clk(clk),
      .cyc(cyc),
      .q(i)
  );
  holder #(
      .T(ei_t),
      .BASE('h200)
  ) u_ie (
      .clk(clk),
      .cyc(cyc),
      .q(ie)
  );
  always @(posedge clk) begin
    if (cyc > 0) begin
      `checkh(v, 8'('h20 + cyc - 1) ^ (active() ? 8'h5a : 8'h0));
      `checkh(s, 8'('h40 + cyc - 1) ^ (active() ? 8'h3c : 8'h0));
      `checkh(e, 8'('h60 + cyc - 1) ^ (active() ? 8'h96 : 8'h0));
      `checkh(i, ('h100 + cyc - 1) ^ (active() ? 'h5a5 : 'h0));
      `checkh(ie, ('h200 + cyc - 1) ^ (active() ? 'h3c3 : 'h0));
    end
  end

  // Test: targets whose generated names could clash: an element (mem[2]) next to a variable
  // named like it (mem_2), a generate block variable (g[0].x) next to a variable named like it
  // (x_g_0), and an unhooked variable (dpiHooked_mem_2)
  logic [7:0] mem[4] = '{default: 0};
  logic [7:0] mem_2 = 0;
  logic [7:0] x_g_0 = 0;
  logic [7:0] dpiHooked_mem_2 = 0;
  logic [7:0] mem2_r = 0, mem_2_r = 0, gx_r = 0, x_g_0_r = 0;
  for (genvar k = 0; k < 1; ++k) begin : g
    logic [7:0] x = 0;
    always @(posedge clk) x <= x + 8'd1;
  end
  always @(posedge clk) begin
    `checkh(mem[1], 8'(cyc * 2));
    `checkh(mem[2], mem2_r ^ (active() ? 8'h11 : 8'h0));
    `checkh(mem[3], 8'(cyc * 4));
    `checkh(mem_2, mem_2_r ^ (active() ? 8'h22 : 8'h0));
    `checkh(g[0].x, gx_r ^ (active() ? 8'h33 : 8'h0));
    `checkh(x_g_0, x_g_0_r ^ (active() ? 8'h44 : 8'h0));
    `checkh(dpiHooked_mem_2, 8'(cyc * 9));
    for (int k = 0; k < 4; ++k) mem[k] <= mem[k] + 8'(k + 1);
    mem_2 <= mem_2 + 8'd5;
    x_g_0 <= x_g_0 + 8'd7;
    dpiHooked_mem_2 <= dpiHooked_mem_2 + 8'd9;
    mem2_r <= (mem2_r ^ (active() ? 8'h11 : 8'h0)) + 8'd3;
    mem_2_r <= (mem_2_r ^ (active() ? 8'h22 : 8'h0)) + 8'd5;
    gx_r <= (gx_r ^ (active() ? 8'h33 : 8'h0)) + 8'd1;
    x_g_0_r <= (x_g_0_r ^ (active() ? 8'h44 : 8'h0)) + 8'd7;
  end
endmodule
