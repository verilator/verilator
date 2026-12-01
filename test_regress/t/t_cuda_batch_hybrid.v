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
  real r = 0.0;
  logic [63:0] crc = 64'h5aef0c8dd70a4497;

  initial begin
    @(posedge clk);
    $display("start time=%0t realtime=%0g", $time, $realtime);
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    r = $realtime;
    if (cyc == 20) begin
      $display("cyc=%0d time=%0t realtime=%0g next=%0d crc=%x", cyc, $time, r, $time + 1, crc);
      `checkd($time, 64'd205);
      `checkd(crc, 64'hc8dd70a44972ad80);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
