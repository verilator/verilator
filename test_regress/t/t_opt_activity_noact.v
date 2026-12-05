// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t(output int y);
  bit clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;

  assign y = cyc * 3 + 1;

  int checks = 0;
  always @(posedge clk) begin
    checks <= checks + 1;
    if (checks == 20) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
