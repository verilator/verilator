// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  for (genvar i = 0; i < 2; i++) begin : gen
  end
  // Bad: the localparam of the loop index is in each generate block, not in the array of them
  initial $display("%0d", gen.i);
endmodule
