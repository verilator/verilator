// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t (
    input logic clk,
    input logic pick,
    input logic [16383:0] selector,
    input logic [16383:0] item,
    input logic [16383:0] conditional_a,
    input logic [16383:0] conditional_b,
    output logic dynamic_hit,
    output logic masked_hit,
    output logic conditional_hit
);
  always_ff @(posedge clk) begin
    case (selector)
      item: dynamic_hit <= 1'b1;
      default: dynamic_hit <= 1'b0;
    endcase
    casez (selector)
      {4096{4'b10?1}}: masked_hit <= 1'b1;
      default: masked_hit <= 1'b0;
    endcase
    case (selector)
      (pick ? conditional_a : conditional_b): conditional_hit <= 1'b1;
      default: conditional_hit <= 1'b0;
    endcase
  end
endmodule

module tb;
  logic clk;
  logic pick;
  logic [16383:0] selector;
  logic [16383:0] item;
  logic [16383:0] conditional_a;
  logic [16383:0] conditional_b;
  logic dynamic_hit;
  logic masked_hit;
  logic conditional_hit;
  logic [2:0] dynamic_hits;
  logic [2:0] masked_hits;
  logic [2:0] conditional_hits;

  t dut (.*);

  initial begin
    clk = 1'b0;
    for (int i = 0; i < 3; ++i) begin
      selector = {4096{4'b1001}};
      if (i >= 1) selector[1] = ~selector[1];
      if (i == 2) selector[2] = ~selector[2];
      item = i == 1 ? 16384'b0 : selector;
      pick = i == 0;
      conditional_a = selector;
      conditional_b = i == 2 ? selector : ~selector;
      #1;
      clk = 1'b1;
      #1;
      masked_hits[2-i] = masked_hit;
      dynamic_hits[2-i] = dynamic_hit;
      conditional_hits[2-i] = conditional_hit;
      clk = 1'b0;
    end
    `checkh(masked_hits, 3'b110);
    `checkh(dynamic_hits, 3'b101);
    `checkh(conditional_hits, 3'b101);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
