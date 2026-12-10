// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  logic [7:0] dyn[][0:1];
  logic [7:0] assoc[int][0:1];
  initial begin
    $readmemh("not_found.hex", dyn);
    $writememh("not_found.hex", assoc);
  end
endmodule
