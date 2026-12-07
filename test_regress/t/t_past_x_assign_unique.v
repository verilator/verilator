// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Enis Mustafa
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  int cyc = 0;

  // No declaration initializers, so the default sampled values are unknown (IEEE 1800-2023 16.5.1)
  logic [63:0] valid;
  logic [63:0] ready;
  wire [63:0] valid_net = '0;
  logic [99:0] wide;
  struct packed {
    logic flag;
    logic [30:0] data;
  } packed_struct;
  // A declaration initializer keeps the variable in the default, so the default is not a constant
  logic [63:0] mask = '1;

  initial begin
    valid = '0;
    ready = '0;
    wide = '0;
    packed_struct = '0;
  end

  // valid and the others are never non-zero, so only a wrong $past value can make an antecedent
  // true
  assert property (@(posedge clk) (|$past(valid)) |-> (|valid))
  else $stop;
  assert property (@(posedge clk) (|$past(valid_net)) |-> (|valid_net))
  else $stop;
  assert property (@(posedge clk) (|$past(valid[7:0]) && !(|$past(ready[7:0]))) |-> (|valid[7:0]))
  else $stop;
  assert property (@(posedge clk) (|$past(valid, 2)) |-> (|valid))
  else $stop;
  assert property (@(posedge clk) (|$past(wide)) |-> (|wide))
  else $stop;
  assert property (@(posedge clk) (|$past(packed_struct)) |-> (|packed_struct))
  else $stop;
  assert property (@(posedge clk) (|$past(valid & mask)) |-> (|valid))
  else $stop;
  assert property (@(posedge clk) (|$past({valid[3:0], mask[3:0]} & 8'hf0)) |-> (|valid))
  else $stop;

  always @(posedge clk) begin
    if (|$past(valid)) $stop;
    cyc <= cyc + 1;
    if (cyc == 5) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
