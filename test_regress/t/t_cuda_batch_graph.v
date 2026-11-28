// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eduardo Schwarz Danni
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  logic clk = 0;
  logic clk2 = 0;
  always #5 clk = ~clk;
  always #7 clk2 = ~clk2;

  int cyc = 0;
  logic [255:0] r[0:63];
  logic [255:0] c1[0:63];
  logic [255:0] c2[0:63];
  logic [63:0] q[0:3];
  logic [63:0] both = 0;
  logic [63:0] free;
  logic [63:0] lat;

  for (genvar i = 0; i < 64; ++i) begin : g_pipe
    initial r[i] = 256'(i + 1);
    always_comb c1[i] = (r[i] * {r[i][127:0], 128'(i + 5)}) ^ (r[i] >> 17);
    always_comb c2[i] = (c1[i] * c1[i]) ^ (c1[i] << 9) ^ r[(i + 1) % 64];
    always @(posedge clk) r[i] <= c2[i] + 256'(i);
  end
  for (genvar j = 0; j < 4; ++j) begin : g_light
    initial q[j] = 64'(j + 3);
    always @(posedge clk2) q[j] <= (q[j] * 64'd1442695040888963407) ^ (q[j] >> 3);
  end

  always @(posedge clk or posedge clk2) both <= both + r[3][63:0] + q[1];
  always_comb free = both ^ q[2];
  always_latch if (both[0]) lat = q[3] ^ free;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 20) begin
      $display("r0=%x q0=%x free=%x lat=%x", r[0][63:0], q[0], free, lat);
      `checkh(r[0][63:0], 64'h0f6406d7cc4e6037);
      `checkh(q[0], 64'ha77f418269a91ede);
      `checkh(free, 64'h2134bd62c4915791);
      `checkh(lat, 64'h78c85885189168a4);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
