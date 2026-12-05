// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// A clocked block with few inputs and a large body has an NBA input gate.
module t(output bit [31:0] y, output bit [31:0] z);
  bit clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;

  bit [31:0] a = 0;

  always @(posedge clk) begin
    if (a[0]) begin
      a <= a + 32'd1;
      y[0] <= a[0] ^ 1'b1;
      y[1] <= a[1] ^ 1'b0;
      y[2] <= a[2] ^ 1'b1;
      y[3] <= a[3] ^ 1'b0;
      y[4] <= a[4] ^ 1'b1;
      y[5] <= a[5] ^ 1'b0;
      y[6] <= a[6] ^ 1'b1;
      y[7] <= a[7] ^ 1'b0;
      y[8] <= a[8] ^ 1'b1;
      y[9] <= a[9] ^ 1'b0;
      y[10] <= a[10] ^ 1'b1;
      y[11] <= a[11] ^ 1'b0;
      y[12] <= a[12] ^ 1'b1;
      y[13] <= a[13] ^ 1'b0;
      y[14] <= a[14] ^ 1'b1;
      y[15] <= a[15] ^ 1'b0;
      y[16] <= a[16] ^ 1'b1;
      y[17] <= a[17] ^ 1'b0;
      y[18] <= a[18] ^ 1'b1;
      y[19] <= a[19] ^ 1'b0;
      y[20] <= a[20] ^ 1'b1;
      y[21] <= a[21] ^ 1'b0;
      y[22] <= a[22] ^ 1'b1;
      y[23] <= a[23] ^ 1'b0;
      y[24] <= a[24] ^ 1'b1;
      y[25] <= a[25] ^ 1'b0;
      y[26] <= a[26] ^ 1'b1;
      y[27] <= a[27] ^ 1'b0;
      y[28] <= a[28] ^ 1'b1;
      y[29] <= a[29] ^ 1'b0;
      y[30] <= a[30] ^ 1'b1;
      y[31] <= a[31] ^ 1'b0;
    end
  end

  bit gclk;
  bit [31:0] qh;
  always @(posedge clk) begin
    gclk = a[0] ^ a[1] ^ a[2] ^ a[3];
  end
  always @(posedge gclk) qh <= a;

  always @* z = qh ^ 32'h12345678;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 100) $finish;
  end

  final begin
    $display("SUM %h", y ^ z ^ a ^ qh ^ cyc);
    $write("*-* All Finished *-*\n");
  end
endmodule
