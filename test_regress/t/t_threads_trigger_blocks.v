// DESCRIPTION: Verilator: Sparse and simultaneous clocks preserve held and delayed state
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input logic [192:0] clocks,
    input logic [30:0] data,
    output logic [30:0] value[193],
    output logic [30:0] delayed[193],
    output logic [30:0] falling[193]
);
  for (genvar i = 0; i < 193; ++i) begin : lane
    initial begin
      value[i] = 0;
      delayed[i] = 0;
      falling[i] = 0;
    end
    always @(posedge clocks[i]) begin
      value[i] <= data ^ 31'(i);
      delayed[i] <= value[i];
    end
    always @(negedge clocks[i]) falling[i] <= value[i] ^ data;
  end
endmodule
