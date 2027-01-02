// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  event e;
  int x;

  initial begin
    automatic int n = 1;
    x <= repeat (n) @e 1;
  end
endmodule
