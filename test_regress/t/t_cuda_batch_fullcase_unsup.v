// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eduardo Schwarz Danni
// SPDX-License-Identifier: CC0-1.0

module t;
  logic clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  int r = 0;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    case (cyc[1:0])  // synopsys full_case parallel_case
      2'd0: r <= 1;
      2'd1: r <= 2;
    endcase
    if (cyc == 5) $finish;
  end
endmodule
