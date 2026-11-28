// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eduardo Schwarz Danni
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  logic clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  logic [19:0] src = 0;
  logic [19:0] dly;
  int done = 0;

  for (genvar i = 0; i < 20; ++i) begin : g_dly
    assign #1 dly[i] = src[i];
  end

  task automatic step(input bit early);
    #2;
    if (early) return;
    #3;
    done = done + 1;
  endtask

  initial begin
    step(1'b1);
    step(1'b0);
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;
    src <= src + 20'd3;
    if (cyc == 10) begin
      `checkd(dly, 20'd30);
      `checkd(done, 1);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
