// DESCRIPTION: Verilator: Check clock edges through non-inlined input ports
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Michael Bedford Taylor
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module receiver (
    input logic clk,
    output int rises = 0,
    falls = 0
);
  /*verilator no_inline_module*/
  always @(posedge clk) rises <= rises + 1;
  always @(negedge clk) falls <= falls + 1;
endmodule

module relay (
    input logic clk,
    output int rises[2],
    falls[2]
);
  /*verilator no_inline_module*/
  for (genvar i = 0; i < 2; ++i) begin : gen_receiver
    receiver inner (clk, rises[i], falls[i]);
  end
endmodule

module t;
  logic clk = 0;
  int rises[2][2], falls[2][2];
  for (genvar i = 0; i < 2; i++) begin : gen_relay
    relay u (
        clk,
        rises[i],
        falls[i]
    );
  end
  initial begin
    #1;
    // IEEE 1800-2023 9.4.2 counts an observed X/Z-to-0 transition as a negedge.
    // With Verilator's default clock initialization, the forwarded clock starts at 0.
    foreach (rises[i,j]) begin
      `checkh(rises[i][j], 0);
      `checkh(falls[i][j], 0);
    end
    clk = 1;
    #1 clk = 0;
    #1;
    foreach (rises[i,j]) begin
      `checkh(rises[i][j], 1);
      `checkh(falls[i][j], 1);
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
