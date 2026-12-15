// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eduardo Schwarz Danni
// SPDX-License-Identifier: CC0-1.0

module t;
  logic clk = 0;
  always #5 clk = ~clk;

  class C;
    task automatic wait_one();
      #1;
      $display("waited");
    endtask
  endclass

  initial begin
    C c;
    c = new;
    c.wait_one();
    $finish;
  end
endmodule
