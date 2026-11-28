// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eduardo Schwarz Danni
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t;
  logic clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  int a = 0;
  int b = 0;

  initial begin
    forever begin
      #10 a = a + 1;
      #0 b = a * 2;
    end
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;
    assert (b == a * 2 || b == a * 2 - 2);
    if (cyc == 30) begin
      $display("cyc=%0d a=%0d b=%0d time=%0t realtime=%0g", cyc, a, b, $time, $realtime);
      `checkd(a, 30);
      `checkd(b, 60);
      `checkd($time, 64'd305);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
