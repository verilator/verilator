// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Enis Mustafa
// SPDX-License-Identifier: CC0-1.0

module t (
    input bit clk,
    input logic d,
    output logic y
);
  // The default sampled value of $past(d) stays X in the JSON output
  always @(posedge clk) y <= $past(d);
endmodule
