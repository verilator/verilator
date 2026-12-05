// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  bit clk = 0;
  always #5 clk = ~clk;

  bit en = 0;
  int count = 0;
  int cyc = 0;

  always @(posedge clk) begin
    if (en) begin
      cyc <= cyc + 1;
      count <= count + 1;
    end
  end

  initial begin
    #12 en = 1;
    #200 en = 0;
    #2000;
    $write("RESULT %0d %0d\n", count, cyc);
    if (count != 20) $stop;
    #10;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
