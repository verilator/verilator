// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); $stop; end while(0);
// verilog_format: on

module t;
  logic clk = 0;
  int cycle = 0;

  // Enough independent domains to span multiple trigger words.
  for (genvar i = 0; i < 70; ++i) begin : g
    sub #(
        .WIDTH(15 + 80 * (i % 2))
    ) s (
        clk,
        cycle
    );
  end

  initial begin
    #0;
    repeat (16) begin
      #1;
      ++cycle;
      clk = 1;
      #1;
      clk = 0;
    end
    #1;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule

module sub #(
    parameter WIDTH = 15
) (
    input logic clk,
    input int cycle
);
  logic [WIDTH-1:0] value = '0;
  logic [6:0] array_value[2] = '{default: '0};
  event first, second;
  logic [10:0] mid_pair = '0;
  logic [10:0] early_late = '0;
  logic [14:0] cascade = '0;
  logic [6:0] single = '0;

  // An overlapping domain first becomes active after the clock domain.
  always @(first) mid_pair[4:0] <= mid_pair[4:0] + 5'd1;
  always @(second) mid_pair[10:5] <= mid_pair[10:5] + 6'd1;
  always @(posedge clk) early_late[4:0] <= early_late[4:0] + 5'd1;
  always @(second) early_late[10:5] <= early_late[10:5] + 6'd1;

  // A new NBA iteration in the same time slot must initialize again.
  always @(posedge clk) cascade[6:0] <= cascade[6:0] + 7'd1;
  always @(cascade[6:0]) cascade[14:7] <= cascade[14:7] + 8'd1;
  always @(posedge clk) single <= single + 7'd1;

  // These writes occur in successive Active iterations before one NBA commit.
  // Initializing their shared NBA state again would discard earlier writes.
  always @(posedge clk) begin
    value[6:0] <= value[6:0] + 7'd1;
    array_value[0] <= array_value[0] + 7'd1;
    ->first;
  end
  always @(first) begin
    value[11:7] <= value[11:7] + 5'd1;
    array_value[1] <= array_value[1] + 7'd1;
    ->second;
  end
  always @(second) value[WIDTH-1:12] <= value[WIDTH-1:12] + (WIDTH - 12)'(1);

  always @(negedge clk) begin
    `checkh(value[6:0], 7'(cycle));
    `checkh(value[11:7], 5'(cycle));
    `checkh(value[WIDTH-1:12], (WIDTH - 12)'(cycle));
    `checkh(array_value[0], 7'(cycle));
    `checkh(array_value[1], 7'(cycle));
    `checkh(mid_pair[4:0], 5'(cycle));
    `checkh(mid_pair[10:5], 6'(cycle));
    `checkh(early_late[4:0], 5'(cycle));
    `checkh(early_late[10:5], 6'(cycle));
    `checkh(cascade[6:0], 7'(cycle));
    `checkh(cascade[14:7], 8'(cycle));
    `checkh(single, 7'(cycle));
  end
endmodule
