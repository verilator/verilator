// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%0x exp='h%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);

  int cyc = 0;
  logic [63:0] crc = 64'h5aef0c8d_d70a4497;

  // Issue #9501 reproducer 1: slice of wider variable assigned constant >= 2^32
  logic a_init = 1'b1;
  logic [64:0] s_wide;
  assign s_wide[63:0] = 64'h100000000;
  logic y_init_shl;
  assign y_init_shl = a_init << s_wide[63:0];

  // Issue #9501 reproducer 2: packed struct field slice >= 2^32
  typedef struct packed {
    logic [7:0] f3;
    logic [62:0] f2;
    logic [7:0] f0;
  } s_t;
  s_t s_struct;
  assign s_struct.f3 = 8'h0;
  assign s_struct.f2 = 63'h7ffffffffffffff0;
  assign s_struct.f0 = 8'h0;
  logic [63:0] a_struct = 64'h1;
  logic [63:0] y_struct_shl;
  assign y_struct_shl = a_struct << s_struct.f2[56:1];

  // Slice constant >= 2^32 whose low 32 bits are non-zero (3 < width)
  logic [64:0] s_wide_nz;
  assign s_wide_nz[63:0] = 64'h100000004;

  // Runtime-varying shifts across <<, <<<, >>, >>>, always_comb, concat/sel LHS
  logic [63:0] y_shl;
  logic [63:0] y_shls;
  logic [63:0] y_shr;
  logic signed [63:0] y_shrs;
  logic [63:0] y_comb;
  logic [63:0] y_cat_shl;
  logic [63:0] y_cat_shr;
  logic [63:0] y_sel_shl;
  logic [63:0] y_sel_shr;
  logic [3:0] y_sum_shr;

  assign y_shl = crc << s_wide[63:0];
  assign y_shls = crc <<< s_wide[63:0];
  assign y_shr = crc >> s_wide[63:0];
  assign y_shrs = signed'(crc) >>> s_wide[63:0];

  always_comb begin
    y_comb = (crc << s_wide_nz[63:0]) | (crc >> s_wide_nz[63:0]);
  end

  assign y_cat_shl = {crc[31:0], crc[63:32]} << s_wide[63:0];
  assign y_cat_shr = {crc[31:0], crc[63:32]} >> s_wide[63:0];
  assign y_sel_shl = crc[63:0] << s_wide_nz[63:0];
  assign y_sel_shr = crc[63:0] >> s_wide_nz[63:0];
  assign y_sum_shr = (crc[3:0] >> s_wide_nz[63:0]) + (crc[7:4] >> s_wide_nz[63:0]);

  always @(posedge clk) begin
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};

    `checkh(y_init_shl, 1'b0);
    `checkh(y_struct_shl, 64'h0);
    `checkh(y_shl, 64'h0);
    `checkh(y_shls, 64'h0);
    `checkh(y_shr, 64'h0);
    `checkh(y_shrs, crc[63] ? -64'sd1 : 64'sd0);
    `checkh(y_comb, 64'h0);
    `checkh(y_cat_shl, 64'h0);
    `checkh(y_cat_shr, 64'h0);
    `checkh(y_sel_shl, 64'h0);
    `checkh(y_sel_shr, 64'h0);
    `checkh(y_sum_shr, 4'h0);

    if (cyc == 10) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
