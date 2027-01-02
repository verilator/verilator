// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Targets wider than 32 bits, around the 64 bit limit of a DPI result, 2-state and 4-state, and
// in an interface. While 20 <= $time < 50 (the clock edges at 25, 35 and 45), every read of a
// bound target sees its value XOR the mask of its slot, repeated every 64 bits.

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

package pkg;
  function automatic bit active();
    return $time >= 20 && $time < 50;
  endfunction
endpackage

interface bus_if;
  logic [99:0] data;
endinterface

module sub (
    input logic [127:0] seed,
    output logic [127:0] q,
    output logic [127:0] q2,
    output logic [32:0] q33,
    output logic [47:0] q48,
    output longint q64,
    output logic [64:0] q65,
    output logic [70:0] ql,
    output bit [99:0] qb
);
  logic [127:0] v;
  logic [127:0] v2;
  logic [32:0] v33;
  logic [47:0] v48;
  longint v64;
  logic [64:0] v65;
  logic [70:0] vl;
  bit [99:0] vb;
  always_comb v = seed;
  always_comb v2 = ~seed;
  assign v33 = seed[32:0];
  assign v48 = seed[47:0];
  assign v64 = seed[63:0];
  assign v65 = seed[64:0];
  assign vl = seed[70:0];
  assign vb = seed[99:0];
  assign q = v;
  assign q2 = v2;
  assign q33 = v33;
  assign q48 = v48;
  assign q64 = v64;
  assign q65 = v65;
  assign ql = vl;
  assign qb = vb;
endmodule

module t;
  import pkg::*;

  logic clk = 0;
  int cyc = 0;
  logic [127:0] seed;
  logic [127:0] q, q2;
  logic [32:0] q33;
  logic [47:0] q48;
  longint q64;
  logic [64:0] q65;
  logic [70:0] ql;
  bit [99:0] qb;

  assign seed = {
    32'h89ab_cdef + 32'(cyc),
    32'h0123_4567 ^ 32'(cyc),
    32'hdead_0000 + 32'(cyc),
    32'(cyc) * 32'h0101_0101
  };

  sub s0 (
      .seed(seed),
      .q(q),
      .q2(q2),
      .q33(q33),
      .q48(q48),
      .q64(q64),
      .q65(q65),
      .ql(ql),
      .qb(qb)
  );

  bus_if bi ();
  assign bi.data = ~seed[99:0];

  always #5 clk = ~clk;

  always @(posedge clk) begin
    `checkh(q, seed ^ (active() ? {2{64'h0f0f_0f0f_5a5a_5a5a}} : 128'h0));
    `checkh(q2, ~seed ^ (active() ? {2{64'h3c3c_3c3c_c3c3_c3c3}} : 128'h0));
    `checkh(q33, seed[32:0] ^ (active() ? 33'h1_a5a5_a5a5 : 33'h0));
    `checkh(q48, seed[47:0] ^ (active() ? 48'h9696_5a5a_3c3c : 48'h0));
    `checkh(q64, seed[63:0] ^ (active() ? 64'h7ead_beef_cafe_f00d : 64'h0));
    `checkh(q65, seed[64:0] ^ (active() ? 65'({2{64'h0123_4567_89ab_cdef}}) : 65'h0));
    `checkh(ql, seed[70:0] ^ (active() ? 71'({2{64'hfedc_ba98_7654_3210}}) : 71'h0));
    `checkh(qb, seed[99:0] ^ (active() ? 100'({2{64'h5555_aaaa_5555_aaaa}}) : 100'h0));
    `checkh(bi.data, ~seed[99:0] ^ (active() ? 100'({2{64'ha5a5_0f0f_a5a5_0f0f}}) : 100'h0));
    cyc <= cyc + 1;
    if (cyc == 7) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
