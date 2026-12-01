// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2020 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  int cyc = 0;

  logic [7:0] strobe_out;
  task static strobe_task(input logic [7:0] di, output logic [7:0] dout);
    logic [7:0] loc;
    loc = di + 8'd1;
    dout = ~di;
    $strobe("[%0t] task di=%0h dout=%0h loc=%0h", $time, di, dout, loc);
  endtask
  task static strobe_task2(input logic [7:0] di, output logic [7:0] dout);
    dout = di + 8'd3;
    $strobe("[%0t] task2 di=%0h dout=%0h", $time, di, dout);
  endtask
  function automatic int strobe_func(input int di);
    int twice = di * 2;
    $strobe("[%0t] func di=%0d twice=%0d", $time, di, twice);
    return twice;
  endfunction

  // Test loop
  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 10) begin
      $strobe("[%0t] cyc=%0d", $time, cyc);
      $strobe("[%0t] cyc=%0d also", $time, cyc);
    end
    else if (cyc == 13) begin
      strobe_task(cyc[7:0], strobe_out);
      strobe_task2(cyc[7:0] + 8'd1, strobe_out);
    end
    else if (cyc == 14) begin
      if (strobe_func(cyc) != 28) $stop;
    end
    else if (cyc == 17) begin
      $strobeb(cyc, "b");
    end
    else if (cyc == 18) begin
      $strobeh(cyc, "h");
    end
    else if (cyc == 19) begin
      $strobeo(cyc, "o");
    end
    else if (cyc == 22) begin
      $strobe("[%0t] cyc=%0d new-strobe", $time, cyc);
    end
    else if (cyc == 24) begin
      $monitoroff;
    end
    else if (cyc == 26) begin
      $monitoron;
    end
    else if (cyc == 30) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
