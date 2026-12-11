// DESCRIPTION: Verilator: Verilog Test module for slice/concat/port 'alias'
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module bswap (
    inout wire [15:0] a,
    inout wire [15:0] b
);
  alias {a[7:0], a[15:8]} = b;
endmodule

module pass_io (
    inout wire [7:0] p,
    inout wire [7:0] q
);
  alias p = q;
endmodule

module t (
    input clk
);
  wire [15:0] f_in = 16'h1234;
  wire [15:0] f_out;
  bswap u_fwd (.a(f_in), .b(f_out));

  wire [15:0] b_out;
  wire [15:0] b_in = 16'habcd;
  bswap u_bwd (.a(b_out), .b(b_in));

  // Disjoint internal slices + unit replication
  wire [7:0] bus;
  wire [3:0] lo_drv = 4'h5;
  wire [3:0] hi_drv = 4'ha;
  alias bus[3:0] = {lo_drv[3:2], lo_drv[1:0]};
  alias bus[7:4] = hi_drv;

  // Bare alias chained onto a child port-to-port alias
  wire [7:0] ch_a = 8'h6c;
  wire [7:0] ch_b;
  wire [7:0] ch_c;
  pass_io u_pass (.p(ch_a), .q(ch_b));
  alias ch_b = ch_c;

  // Declare halves first so pull nets rewrite to concats and split
  wire [1:0] pu_hi, pu_lo;
  tri1 [3:0] pu_w;
  alias pu_w = {pu_hi, pu_lo};

  wire [1:0] pd_hi, pd_lo;
  tri0 [3:0] pd_w;
  alias pd_w = {pd_hi, pd_lo};

  always @(posedge clk) begin
    if (f_out !== 16'h3412) $stop;
    if (b_out !== 16'hcdab) $stop;
    if (bus !== 8'ha5) $stop;
    if (ch_b !== 8'h6c || ch_c !== 8'h6c) $stop;
    if (pu_hi !== 2'b11 || pu_lo !== 2'b11 || pu_w !== 4'hf) $stop;
    if (pd_hi !== 2'b00 || pd_lo !== 2'b00 || pd_w !== 4'h0) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
