// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t (
    input clk
);

  int cyc = 0;
  logic [63:0] a = 1;

  // A loop with many iterations
  always_ff @(posedge clk) begin
    logic [63:0] x;
    x = a;
    for (int i = 0; i < 65; ++i) begin
      x = (x * 64'h9e3779b97f4a7c15) ^ (x >> 7);
      x = (x * 64'hbf58476d1ce4e5b9) ^ (x >> 11);
      x = (x * 64'h94d049bb133111eb) ^ (x >> 13);
    end
    a <= x;
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;
    case (cyc)
      1: `checkh(a, 64'hdbbb6879ed4d907e);
      2: `checkh(a, 64'h55aa1d093a8ebe75);
      3: `checkh(a, 64'h1c4d37b1d822b6b6);
      4: `checkh(a, 64'hdd61304b5d05b2e6);
      5: begin
        `checkh(a, 64'hbf5bec34ce404618);
        $write("*-* All Finished *-*\n");
        $finish;
      end
      default: ;
    endcase
  end

endmodule
