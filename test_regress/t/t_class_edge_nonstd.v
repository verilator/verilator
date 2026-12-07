// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

class C;
endclass

module t;
  C c;

  always @(posedge c) $display("posedge c");
  always @(negedge c) $display("negedge c");
  always @(edge c) $display("edge c");
endmodule
