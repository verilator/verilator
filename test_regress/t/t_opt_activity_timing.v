// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

// An initial block that waits is a resumable coroutine, not a one-shot
// writer. A group gated only by the register must still observe the late
// update of 'm'.
module t;
  bit clk = 0;
  always #5 clk = ~clk;

  bit q = 0;
  bit [7:0] m = 0;
  bit [7:0] y;

  always @(posedge clk) q <= 1;

  initial begin
    @(posedge clk);
    @(posedge clk);
    m = 8'h5a;
  end

  always @* y = m ^ {7'b0, q};

  int cyc = 0;
  always @(posedge clk) begin
    cyc <= cyc + 1;
    #1;
    if (cyc == 1) `checkh(y, 8'h01);
    if (cyc == 4) begin
      `checkh(y, 8'h5b);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
