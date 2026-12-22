// DESCRIPTION: Verilator: Verilog Test module
//
// Selects of bits a step of 256 apart, and conditional writes of single bits, whose vertices
// hash alike but for their low bits, spread evenly over the hash tables of the DFG vertex caches
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Meta Platforms, Inc. and affiliates
// SPDX-License-Identifier: CC0-1.0

module t (
    input logic [512*256-1:0] a,
    input logic [511:0] c,
    output logic [511:0] o,
    input logic [499:0] sel,
    input logic [499:0] d,
    output logic [3499:0] v
);
  for (genvar i = 0; i < 512; ++i) begin : gen_sel
    assign o[i] = a[i*256] ^ c[i];
  end
  always_comb begin
    v = '0;
    for (int i = 0; i < 500; ++i) if (sel[i]) v[i*7] = d[i];
  end
endmodule
