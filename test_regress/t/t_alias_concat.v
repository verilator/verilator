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
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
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

  // Little-endian [1:8] aliases (bare, sliced, concat) and opposite endianness ([1:8] <-> [7:0])
  // verilator lint_off ASCRANGE
  wire [1:8] le_a = crc[7:0];
  wire [1:8] le_b;
  wire [1:8] le_sw;
  wire [1:8] opp_le = crc[15:8];
  wire [7:0] opp_be;
  wire [7:0] opp_be2;
  wire [1:8] opp_le2;
  wire [1:8] opp_port_le = crc[31:24];
  wire [7:0] opp_port_be;
  // verilator lint_on ASCRANGE
  alias le_a = le_b;
  alias {le_a[5:8], le_a[1:4]} = le_sw;
  alias opp_le = opp_be;
  assign opp_le2[1:4] = crc[23:20];
  assign opp_be2[3:0] = crc[19:16];
  alias opp_be2[7:4] = opp_le2[1:4];
  alias opp_be2[3:0] = opp_le2[5:8];
  EndianTest endian_test (.a(opp_port_le), .b(opp_port_be));

  // Declare halves first so pull nets rewrite to concats and split
  tri1 [1:0] pu_hi;
  tri1 [2:0] pu_lo;
  tri1 [4:0] pu_w;
  alias pu_w = {pu_hi, pu_lo};

  tri0 [1:0] pd_hi;
  tri0 [2:0] pd_lo;
  tri0 [4:0] pd_w;
  alias pd_w = {pd_hi, pd_lo};

  // Legal cumulative overlapping slice aliases (IEEE 1800-2023 10.11)
  wire [15:0] bus16;
  wire [11:0] low12;
  wire [11:0] high12;
  assign low12 = crc[11:0];
  assign high12[11:8] = crc[15:12];
  alias bus16[11:0] = low12;
  alias bus16[15:4] = high12;

  // Preserve local dtype/signedness across slice rewrites in both directions
  wire [7:0] s_raw = crc[23:16];
  wire signed [3:0] s_lo;
  alias s_lo = s_raw[3:0];
  // verilator lint_off WIDTHEXPAND
  wire signed [7:0] s_ext = s_lo;
  // verilator lint_on WIDTHEXPAND

  wire signed [3:0] s_canon;
  wire [7:0] u_wrap = crc[31:24];
  alias u_wrap[3:0] = s_canon;

  typedef struct packed {
    logic [3:0] hi;
    logic [2:0] lo;
  } pair_t;
  wire [6:0] raw_pkt = crc[38:32];
  wire pair_t pkt;
  alias pkt = raw_pkt[6:0];

  // wire and tri are equivalent net types (IEEE 1800-2023 6.6.1, 10.11)
  wire [3:0] wt_a = crc[42:39];
  tri [3:0] wt_b;
  alias wt_a = wt_b;

  // Cumulative bare and sliced transitive triples (IEEE 1800-2023 10.11)
  wire [7:0] bare_a = crc[47:40];
  wire [7:0] bare_b;
  wire [7:0] bare_c;
  alias bare_a = bare_b;
  alias bare_b = bare_c;
  alias bare_a = bare_c;

  wire [7:0] sl_a = crc[55:48];
  wire [7:0] sl_b;
  wire [7:0] sl_c;
  alias sl_a[7:0] = sl_b;
  alias sl_b[7:0] = sl_c;
  alias sl_a[7:0] = sl_c;

  // Partially aliased internal net with tristate drivers on unaliased bits
  wire [7:0] tri_a;
  wire [7:0] tri_b;
  assign tri_a[3:0] = crc[59:56];
  assign tri_b[7:4] = crc[60] ? crc[63:60] : 4'bz;
  assign tri_b[7:4] = !crc[60] ? ~crc[63:60] : 4'bz;
  alias tri_a[3:0] = tri_b[3:0];

  // Wide multi-word non-power-of-2 bus with whole-net, narrow-slice, and split-slice aliases
  wire [254:0] wide_canon;
  wire [254:0] wide_whole;
  wire [7:0] wide_s0;
  wire [14:0] wide_s1;
  wire [11:0] wide_s2;
  wire [254:0] wide_mix;
  assign wide_canon[7:0] = crc[42:35];
  assign wide_s0 = crc[34:27];
  assign wide_whole[127:16] = {crc[47:0], crc};
  assign wide_s1 = crc[26:12];
  assign wide_canon[242:143] = {crc[35:0], crc};
  assign wide_s2 = crc[11:0];
  alias wide_whole = wide_canon;
  alias wide_whole[15:8] = wide_s0;
  alias wide_whole[142:128] = wide_s1;
  alias wide_whole[254:243] = wide_s2;
  alias wide_mix[254:243] = wide_canon[254:243];
  alias wide_mix[15:0] = wide_canon[15:0];
  alias wide_mix[142:128] = wide_canon[142:128];
  assign wide_mix[127:116] = crc[11:0];
  assign wide_mix[149:143] = crc[6:0];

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
      `checkh(le_b, crc[7:0]);
      `checkh(le_b[1:4], crc[7:4]);
      `checkh(le_b[5:8], crc[3:0]);
      `checkh(le_sw[1:4], crc[3:0]);
      `checkh(le_sw[5:8], crc[7:4]);
      `checkh(opp_be, crc[15:8]);
      `checkh(opp_be[7:4], opp_le[1:4]);
      `checkh(opp_be[3:0], opp_le[5:8]);
      `checkh(opp_be[7], opp_le[1]);
      `checkh(opp_be[0], opp_le[8]);
      `checkh(opp_be2, crc[23:16]);
      `checkh(opp_le2, crc[23:16]);
      `checkh(opp_le2[1:4], crc[23:20]);
      `checkh(opp_le2[5:8], crc[19:16]);
      `checkh(opp_port_be, crc[31:24]);
      `checkh(pu_hi, 2'b11);
      `checkh(pu_lo, 3'b111);
      `checkh(pu_w, 5'h1f);
      `checkh(pd_hi, 2'b00);
      `checkh(pd_lo, 3'b000);
      `checkh(pd_w, 5'h00);
      `checkh(bus16, crc[15:0]);
      `checkh(high12, crc[15:4]);
      `checkh(s_lo < 4'sd0, crc[19]);
      `checkh(s_lo >>> 1, $signed({crc[19], crc[19:17]}));
      `checkh(s_ext, {{4{crc[19]}}, crc[19:16]});
      `checks($sformatf("%0d", s_lo), $sformatf("%0d", $signed(crc[19:16])));
      `checkh(s_canon, crc[27:24]);
      `checkh(u_wrap[3:0] < 4'sd1, crc[27:24] == 4'd0);
      `checkh(u_wrap[3:0] >>> 1, $signed({1'b0, crc[27:25]}));
      `checks($sformatf("%0d", u_wrap[3:0]), $sformatf("%0d", crc[27:24]));
      `checkh(pkt.hi, crc[38:35]);
      `checkh(pkt.lo, crc[34:32]);
      `checkh(wt_b, crc[42:39]);
      `checkh(bare_b, crc[47:40]);
      `checkh(bare_c, crc[47:40]);
      `checkh(sl_b, crc[55:48]);
      `checkh(sl_c, crc[55:48]);
      `checkh(tri_b, {crc[60] ? crc[63:60] : ~crc[63:60], crc[59:56]});
      `checkh(wide_whole[15:0], {crc[34:27], crc[42:35]});
      `checkh(wide_whole[127:16], {crc[47:0], crc});
      `checkh(wide_whole[142:128], crc[26:12]);
      `checkh(wide_whole[242:143], {crc[35:0], crc});
      `checkh(wide_whole[254:243], crc[11:0]);
      `checkh(wide_canon[15:0], {crc[34:27], crc[42:35]});
      `checkh(wide_canon[254:243], crc[11:0]);
      `checkh(wide_mix[11:4], {crc[30:27], crc[42:39]});
      `checkh(wide_mix[135:130], crc[19:14]);
      `checkh(wide_mix[254:243], crc[11:0]);
      `checkh(wide_mix[135:120], {crc[19:12], crc[11:4]});
      `checkh(wide_mix[127:116], crc[11:0]);
      `checkh(wide_mix[149:143], crc[6:0]);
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

module EndianTest (
    // verilator lint_off ASCRANGE
    inout wire [1:8] a,
    // verilator lint_on ASCRANGE
    inout wire [7:0] b
);
  alias a = b;
endmodule
