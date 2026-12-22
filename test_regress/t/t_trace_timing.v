// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2022 Antmicro Ltd
// SPDX-License-Identifier: CC0-1.0

`define STRINGIFY(x) `"x`"

module t;
  localparam CLK_PERIOD = 10;
  localparam CLK_HALF_PERIOD = CLK_PERIOD / 2;

  logic rst;
  logic clk;
  logic a;
  logic b;
  logic c;
  logic d;
  logic [64:0] w;
  struct packed {
    logic [2:0] hi;
    logic lo;
  } s;
  event ev;

  initial forever clk = #CLK_HALF_PERIOD ~clk;

  initial begin
    $dumpfile(`STRINGIFY(`TEST_DUMPFILE));
    $dumpoff;  // Ignored before $dumpvars
    $dumpon;
    $dumpvars;

    // Dump is suspended, with all values shown as x, between $dumpoff and $dumpon
    #(3 * CLK_PERIOD) $dumpoff;
    #(4 * CLK_PERIOD) $dumpon;
    // No x when no time passes between them
    #(1 * CLK_PERIOD) begin
      $dumpoff;
      $dumpon;
    end
    #(1 * CLK_PERIOD) $dumpoff;
    $dumpon;
  end

  always begin
    rst = 1;
    clk = 0;
    a = 0;
    c = 0;
    b = ~b;
    d = 0;

    fork
      #(10 * CLK_PERIOD) b = 0;
    join_none

    while (b) begin
      c = ~c;
      w = {w[63:0], c};
      s = {s[2:0], c};
      ->ev;
      #CLK_PERIOD;
    end

    $write("[%0t] Done\n", $time);
    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
