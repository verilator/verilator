// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface Iface;
  int x = 0;
endinterface

module t;

  bit clk = 0;
  always #5 clk = ~clk;

  Iface intf ();
  virtual Iface vif = intf;

  int cyc = 0;
  int y = 0;
  int z = 0;
  int viaVif = 0;
  int viaVifDly = 0;

  // The clocked read through 'vif' must see the value of 'intf.x' from before the NBA
  always @(posedge clk) viaVifDly <= viaVif;
  always @(posedge clk) z <= y;
  always @(posedge clk) begin
    intf.x <= cyc + 10;
    y <= cyc + 10;
  end
  always @(posedge clk) viaVif <= vif.x;

  // Check on the other edge, so the checks do not affect the ordering of the logic above
  always @(negedge clk) begin
    cyc <= cyc + 1;
    if (cyc >= 3) begin
      `checkd(y, cyc + 10);
      `checkd(z, cyc + 9);
      `checkd(viaVif, cyc + 9);
      `checkd(viaVifDly, cyc + 8);
    end
    if (cyc == 10) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
