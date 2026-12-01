// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eduardo Schwarz Danni
// SPDX-License-Identifier: CC0-1.0

module t;
  logic clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  logic [63:0] a = 64'h1;
  logic [63:0] b = 64'h7;
  logic [63:0] c = 64'h3;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 300) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  always @(posedge clk) begin
    a <= a * 64'd6364136223846793005 + 64'd1442695040888963407;
    $display("a %0d %0d", cyc, a[15:0]);
  end

  always @(posedge clk) begin
    b <= {b[62:0], b[63] ^ b[62] ^ b[60] ^ b[59]};
    $display("b %0d %0d with a longer record than the other block %0d", cyc, b[15:0], b[31:16]);
  end

  always @(posedge clk) begin
    c <= c ^ (c << 13) ^ (c >> 7) ^ (c << 17);
    $display("c %0d %0d", cyc, c[7:0]);
  end
endmodule
