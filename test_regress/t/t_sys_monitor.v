// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2020 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  int cyc = 0;

  function automatic int monitor_func2(input int di);
    $monitor("[%0t] func2 di=%0d", $time, di);
    return di;
  endfunction
  function automatic int monitor_func(input int di);
    $monitor("[%0t] func di=%0d", $time, di);
    return di;
  endfunction

  // Test loop
  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 10) begin
      $monitor("[%0t] cyc=%0d", $time, cyc);
    end
    else if (cyc == 14) begin
      if (monitor_func(cyc) != 14) $stop;
    end
    else if (cyc == 15) begin
      if (monitor_func2(cyc) != 15) $stop;
    end
    else if (cyc == 17) begin
      $monitorb(cyc, "b");
    end
    else if (cyc == 18) begin
      $monitorh(cyc, "h");
    end
    else if (cyc == 19) begin
      $monitoro(cyc, "o");
    end
    else if (cyc == 22) begin
      $monitor("[%0t] cyc=%0d new-monitor", $time, cyc);
    end
    else if (cyc == 24) begin
      $monitoroff;
    end
    else if (cyc == 26) begin
      $monitoron;
    end
    else if (cyc == 30) begin
      $monitoroff;  // To avoid inconsistent output between --vlt and --vltmt
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
