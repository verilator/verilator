// DESCRIPTION: Verilator: Verilog Test module for SystemVerilog 'alias'
//
// Simple bi-directional alias test.
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2013 Jeremy Bennett
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);
  int cyc;
  reg [63:0] crc;
  reg [63:0] sum;

  // 32-bit byte-swap port aliases (forward and backward)
  wire [31:0] x_fwd = crc[31:0];
  wire [31:0] y_fwd;
  wire [31:0] x_bwd;
  wire [31:0] y_bwd = crc[63:32];
  Test test1 (.a(x_fwd), .b(y_fwd));
  Test test2 (.a(x_bwd), .b(y_bwd));

  // Disjoint internal slice/concat aliases (non-power-of-2 width)
  wire [14:0] bus;
  wire [6:0] lo_drv = crc[6:0];
  wire [7:0] hi_drv = crc[14:7];
  alias bus[6:0] = {lo_drv[6:4], lo_drv[3:0]};
  alias bus[14:7] = hi_drv;

  // Non-zero-based [high:low] and ascending [low:high] ranges
  wire [8:2] nz_in = crc[6:0];
  wire [6:0] nz_out;
  alias {nz_in[5:2], nz_in[8:6]} = nz_out;

  // verilator lint_off ASCRANGE
  wire [1:7] asc_in = crc[13:7];
  // verilator lint_on ASCRANGE
  wire [6:0] asc_out;
  alias {asc_in[4:7], asc_in[1:3]} = asc_out;

  // Declare halves first so pull nets rewrite to concats and split
  wire [1:0] pu_hi;
  wire [2:0] pu_lo;
  tri1 [4:0] pu_w;
  alias pu_w = {pu_hi, pu_lo};

  wire [1:0] pd_hi;
  wire [2:0] pd_lo;
  tri0 [4:0] pd_w;
  alias pd_w = {pd_hi, pd_lo};

  always @(posedge clk) begin
`ifdef TEST_VERBOSE
    $write("[%0t] cyc==%0d crc=%x y_fwd=%x x_bwd=%x\n", $time, cyc, crc, y_fwd, x_bwd);
`endif
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    sum <= {x_fwd, y_bwd} ^ {sum[62:0], sum[63] ^ sum[2] ^ sum[0]};
    if (cyc == 0) begin
      crc <= 64'h5aef0c8d_d70a4497;
      sum <= '0;
    end else if (cyc < 10) begin
      sum <= '0;
    end
    if (cyc >= 2) begin
      `checkh(y_fwd, {x_fwd[7:0], x_fwd[15:8], x_fwd[23:16], x_fwd[31:24]});
      `checkh(x_bwd, {y_bwd[7:0], y_bwd[15:8], y_bwd[23:16], y_bwd[31:24]});
      `checkh(y_fwd[11:4], {x_fwd[19:16], x_fwd[31:28]});
      `checkh(bus, crc[14:0]);
      `checkh(lo_drv[5:2], crc[5:2]);
      `checkh(nz_out, {crc[3:0], crc[6:4]});
      `checkh(asc_out, {crc[10:7], crc[13:11]});
      `checkh(pu_hi, 2'b11);
      `checkh(pu_lo, 3'b111);
      `checkh(pu_w, 5'h1f);
      `checkh(pd_hi, 2'b00);
      `checkh(pd_lo, 3'b000);
      `checkh(pd_w, 5'h00);
    end
    if (cyc == 99) begin
      $write("[%0t] cyc==%0d crc=%x sum=%x\n", $time, cyc, crc, sum);
      `checkh(crc, 64'hc77bb9b3784ea091);
      `checkh(sum, 64'h5a3868140accd91d);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule

module Test (
    inout wire [31:0] a,
    inout wire [31:0] b
);
  alias {a[7:0], a[15:8], a[23:16], a[31:24]} = b;
endmodule
