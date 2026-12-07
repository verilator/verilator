// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);
  typedef struct packed {
    logic secret_flag;
    logic secret_data;
  } secret_payload_t;
  typedef struct packed {
    logic [4:0] secret_padding;
    secret_payload_t secret_payload;
  } secret_record_t;

  int cyc = 0;
  secret_record_t secret_record;
  localparam bit secret_limit = 1'b1;
  always_comb secret_record = secret_record_t'(cyc);
  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (secret_record.secret_payload.secret_flag && secret_record.secret_payload.secret_data < secret_limit)
      $write("");
    // verilator coverage_off
    if (cyc == 9) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
    // verilator coverage_on
  end
  for (genvar secret_index = 0; secret_index < 2; secret_index++) begin : secret_loop
    always @(posedge clk) begin
      if (secret_index == 0 && secret_record.secret_payload.secret_flag) $write("");
    end
  end
endmodule
