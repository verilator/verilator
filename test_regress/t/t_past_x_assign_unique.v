// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Enis Mustafa
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
// verilog_format: on

module t (
    input clk
);

  int cyc = 0;

  // No declaration initializers, so the default sampled values are unknown (IEEE 1800-2023 16.5.1)
  logic [62:0] valid;
  logic [64:0] ready;
  wire [64:0] valid_net = '0;
  logic [99:0] wide;
  struct packed {
    logic flag;
    logic [31:0] data;
  } packed_struct;

  initial begin
    valid = '0;
    ready = '0;
    wide = '0;
    packed_struct = '0;
  end

  // The signals are never non-zero, so only a wrong $past value can make an antecedent true
  assert property (@(posedge clk) (|$past(valid)) |-> (|valid))
  else `stop;
  assert property (@(posedge clk) (|$past(valid_net)) |-> (|valid_net))
  else `stop;
  assert property (@(posedge clk) (|$past(valid[7:0]) && !(|$past(ready[7:0]))) |-> (|valid[7:0]))
  else `stop;
  assert property (@(posedge clk) (|$past(valid, 2)) |-> (|valid))
  else `stop;
  assert property (@(posedge clk) (|$past(wide)) |-> (|wide))
  else `stop;
  assert property (@(posedge clk) (|$past(packed_struct)) |-> (|packed_struct))
  else `stop;

  // An operator on an unknown value gives an unknown value, so this is not true on the first tick
  assert property (@(posedge clk) (|$past(~valid)) |-> (cyc > 0))
  else `stop;

  always @(posedge clk) begin
    if (|$past(valid)) `stop;
    cyc <= cyc + 1;
    if (cyc == 5) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
