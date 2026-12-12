// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv, expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: got=%0h exp=%0h\n", `__FILE__, `__LINE__, (gotv), (expv)); `stop; end while (0)
// verilog_format: on

module t (
    input clk
);
  logic [31:0] value = 0;
  wire filtered;
  wire unfiltered;
  trace_selected #(
      .N(3)
  ) selected (
      value,
      filtered
  );
  trace_other other (
      value,
      unfiltered
  );

  always @(posedge clk) begin
    `checkh(filtered, ^value[2:0]);
    `checkh(unfiltered, value[3]);
    value <= value + 1;
    if (value == 16) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule

module trace_selected #(
    parameter int N = 1
) (
    input logic [31:0] a,
    output logic o
);
  logic [N:0] x;
  assign x[0] = 0;
  for (genvar i = 0; i < N; ++i) begin : g
    wire [127:0] _wide = {4{a ^ (32'(i) << 8)}};
    wire _keep = a[0] ^ (i == 1);
    assign x[i+1] = x[i] ^ _wide[32+i];
  end
  assign o = x[N];
endmodule

module trace_other (
    input logic [31:0] a,
    output logic o
);
  wire [127:0] _wide = {4{a}};
  assign o = _wide[35];
endmodule
