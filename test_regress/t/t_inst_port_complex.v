// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv, expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: got=%0x exp=%0x\n", `__FILE__, `__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface port_vif_ifc;
  logic [3:0] d = 4'd1;
  modport mp(input d);
endinterface

module ansi_rename (
  input .ai_rename(ai),
  .bi_rename(bi),
  output wire .ao_rename(ao),
  .bo_rename(bo)
);
  logic ai;
  logic bi;
  logic ao;
  logic bo;
  assign ao = ~ai;
  assign bo = bi;
endmodule

module ansi_split (
  input .ci_30(ci[3:0]),
  input logic [3:0] .ci_74(ci[7:4]),
  output wire .co_30(co[3:0]),
  output logic [3:0] .co_74(co[7:4])
);
  logic [7:0] ci;
  logic [7:0] co;
  assign co = {ci[3:0], ci[7:4]};
endmodule

module ansi_default (
  input logic [3:0] .a(xa) = 4'hA,
  input [3:0] .b(xb) = 4'h5,
  output logic [3:0] .y(xy),
  // verilator lint_off UNUSEDSIGNAL
  input logic .c() = 1'b0
  // verilator lint_on UNUSEDSIGNAL
);
  logic [3:0] xa;
  logic [3:0] xb;
  logic [3:0] xy;
  assign xy = xa ^ xb;
endmodule

module ansi_param #(
  parameter int W = 4
) (
  input [W-1:0] .pi(xi),
  output logic [W-1:0] .po(xo)
);
  logic [W-1:0] xi;
  logic [W-1:0] xo;
  assign xo = xi + {{(W - 1) {1'b0}}, 1'b1};
endmodule

module nansi_rename (
  .ai_rename(ai),
  .bi_rename(bi),
  .ao_rename(ao),
  .bo_rename(bo)
);
  input [3:0] ai;
  input [3:0] bi;
  output [3:0] ao;
  output [3:0] bo;
  assign ao = ai + bi;
  assign bo = ai ^ bi;
endmodule

module nansi_shadow (
  .a(b),
  .y(y)
);
  input [3:0] b;
  output [3:0] y;
  logic [3:0] a;
  assign a = b + 4'd3;
  assign y = a;
endmodule

module nansi_split (
  ci[3:0],
  ci[7:4],
  co[3:0],
  co[7:4]
);
  input [7:0] ci;
  output [7:0] co;
  assign co = {ci[7:4] ^ 4'h5, ~ci[3:0]};
endmodule

module nansi_partsel (
  a[2+:2],
  a[1-:2],
  b[3:0]
);
  input [3:0] a;
  output [3:0] b;
  assign b = {a[1:0], a[3:2]};
endmodule

module nansi_concat (
  {ai, bi},
  {ao, bo}
);
  input [1:0] ai;
  input [1:0] bi;
  output [1:0] ao;
  output [1:0] bo;
  assign ao = ~ai;
  assign bo = bi + 2'd1;
endmodule

module nansi_concat_named (
  .abi({ai, bi}),
  .abo({ao, bo})
);
  input [1:0] ai;
  input [1:0] bi;
  output [1:0] ao;
  output [1:0] bo;
  assign ao = ai ^ bi;
  assign bo = ~bi;
endmodule

module nansi_empty (
  .a(x),
  .c(),
  .y(y)
);
  input [3:0] x;
  output [3:0] y;
  assign y = x ^ 4'hC;
endmodule

module nansi_same_input (
  .p1(aa),
  .p2(aa),
  .y(y)
);
  input [3:0] aa;
  output [3:0] y;
  assign y = aa;
endmodule

module via (
  .a(w),
  .b(w)
);
  inout w;
  wire w;
endmodule

module ansi_via (
  inout .a(w),
  inout .b(w)
);
  wire w;
endmodule

module via_slice #(
  parameter int W = 4
) (
  .lo(w[W-1:0]),
  .hi(w[2*W-1:W]),
  obs
);
  inout [2*W-1:0] w;
  wire [2*W-1:0] w;
  output [2*W-1:0] obs;
  assign obs = w;
endmodule

module nansi_concat_io (
  .p({x, y}),
  .obs({ox, oy})
);
  inout [3:0] x;
  inout [3:0] y;
  wire [3:0] x;
  wire [3:0] y;
  output [3:0] ox;
  output [3:0] oy;
  assign ox = x;
  assign oy = y;
endmodule

module nansi_mixed_direction #(
  parameter int W = 4
) (
  .aio({ai, ao})
);
  input [W-1:0] ai;
  output [W-1:0] ao;
  assign ao = ~ai;
endmodule

module nansi_mixed_3 (
  .aio({ai, ab, ao})
);
  input [1:0] ai;
  inout [1:0] ab;
  output [1:0] ao;
  wire [1:0] ab;
  assign ao = ai ^ ab;
endmodule

module nansi_mixed_sel (
  {a[1:0], b[1:0]},
  .y(y)
);
  input [1:0] a;
  output [1:0] b;
  output [1:0] y;
  assign b = ~a;
  assign y = a;
endmodule

module nansi_multisel (
  arr[1][1:0],
  .y(y)
);
  input [1:0] arr [0:1];
  output [1:0] y;
  assign y = arr[1][1:0];
endmodule

module ansi_rename_collide (
  input logic [3:0] .x(y),
  output logic [3:0] obs
);
  logic [3:0] x = 4'h3;
  logic [3:0] __Vint_x = 4'h5;
  logic [3:0] y;
  assign obs = y ^ x ^ __Vint_x;
endmodule

module ansi_inout_sel_rewrite (
  inout wire [3:0] .p({w_hi, w_lo}),
  input logic drv_en,
  input logic [1:0] drv_val,
  output logic [1:0] obs_hi
);
  wire [1:0] w_hi;
  wire [1:0] w_lo;
  assign w_lo[0] = drv_en ? drv_val[0] : 1'bz;
  assign w_lo[1] = drv_en ? drv_val[1] : 1'bz;
  assign obs_hi = {w_hi[1], w_hi[0]};
endmodule

module via_tri1_split (
  .lo(w[1:0]),
  .hi(w[3:2]),
  .mid(w[2:1]),
  .obs(obs)
);
  inout tri1 [3:0] w;
  output [3:0] obs;
  assign obs = {w[3:2], w[1:0]};
endmodule

module ansi_ref_port (
  input bit clk,
  input int cyc,
  ref int .rp(rvar),
  output int obs
);
  int rvar;
  always @(posedge clk) begin
    if (cyc == 1) rvar <= 32'h1234;
    else if (cyc == 4) `checkh(rvar, 32'h5678)
  end
  assign obs = rvar;
endmodule

module nansi_ref_port (
  .rp(rvar),
  clk,
  cyc,
  obs
);
  input bit clk;
  input int cyc;
  ref int rvar;
  output int obs;
  always @(posedge clk) begin
    if (cyc == 2) rvar <= 32'hABCD;
    else if (cyc == 5) `checkh(rvar, 32'hEF01)
  end
  assign obs = rvar;
endmodule

// Exercise remaining verilog.y ANSI/explicit/virtual-interface port grammar forms
module ansi_grammar_forms (
  input var logic [3:0] .p_vd(vd),
  input var [3:0] .p_vi(vi),
  input signed .p_sg(sg),
  input signed [3:0] .p_sr(sr),
  input virtual port_vif_ifc .p_va(va) = null,
  input virtual interface port_vif_ifc.mp .p_vb(vb),
  input var virtual port_vif_ifc vc = null,
  input var virtual interface port_vif_ifc.mp vd_ifc,
  output logic signed [4:0] sum_o
);
  logic [3:0] vd;
  logic [3:0] vi;
  logic signed sg;
  logic signed [3:0] sr;
  virtual port_vif_ifc va;
  virtual port_vif_ifc.mp vb;
  always_comb begin
    sum_o = 5'(vd) + 5'(vi) + 5'(sr) + 5'(sg);
    if (va != null && vb != null && vc != null && vd_ifc != null) begin
      sum_o = sum_o + 5'(va.d) + 5'(vb.d) + 5'(vc.d) + 5'(vd_ifc.d);
    end
  end
endmodule

// sv-tests coverage: p703, p705 (mh16..mh22), contrib8.2 trailing empty port, pr377, pr3197917, inout
module svt_p703 (
  output .P1(r[3:0]),
  output .P2(r[7:4]),
  ref .Y(x),
  input [7:0] R
);
  logic [7:0] r;
  int x;
  assign r = R;
endmodule

module svt_mh16([5:0] x, wire y, output logic [5:0] xo);
  assign xo = x ^ {6{y}};
endmodule
module svt_mh17(input var integer x, wire y, output integer xo);
  assign xo = x + int'(y);
endmodule
module svt_mh18(output var x, input y);
  assign x = ~y;
endmodule
module svt_mh19(output signed [5:0] x, integer y);
  assign x = 6'(y);
  initial y = -5;
endmodule
module svt_mh20(ref [5:0] x, y, output logic [5:0] xo);
  assign xo = x ^ y;
endmodule
module svt_mh21(ref x [5:0], y, output logic xo);
  assign xo = x[0] ^ y;
endmodule
module svt_mh22(
  input wire integer p_a,
  .p_b(s_b),
  p_c,
  output integer po
);
  logic [5:0] s_b;
  assign po = p_a + int'(s_b) + p_c;
endmodule

// verilator lint_off NULLPORT
module svt_contrib_trail (yo, .a({b, c}), );
// verilator lint_on NULLPORT
  output [3:0] yo;
  input [2:0] b;
  input c;
  assign yo = {b, c};
endmodule

module svt_pr377 (A[0], A[1], A[2], Y);
  input [2:0] A;
  output [2:0] Y;
  assign Y = A;
endmodule

module svt_pr3197917 (arg[7:4], arg[2:0], obs);
  input [7:0] arg;
  output [6:0] obs;
  assign obs = {arg[7:4], arg[2:0]};
endmodule

module svt_inout_dup (w, w);
  inout w;
  wire w;
endmodule

module t (
  input clk
);
  int cyc = 0;

  logic in_a1 = 1'b0;
  logic in_b1 = 1'b0;
  wire out_a1;
  wire out_b1;
  ansi_rename u_ansi_rename (
    .ai_rename(in_a1),
    .bi_rename(in_b1),
    .ao_rename(out_a1),
    .bo_rename(out_b1)
  );

  logic [3:0] sp_i0 = 4'h0;
  logic [3:0] sp_i1 = 4'h0;
  wire [3:0] sp_o0;
  wire [3:0] sp_o1;
  ansi_split u_ansi_split (
    .ci_30(sp_i0),
    .ci_74(sp_i1),
    .co_30(sp_o0),
    .co_74(sp_o1)
  );

  wire [3:0] def_y1;
  ansi_default u_ansi_def_only (
    .y(def_y1)
  );
  logic [3:0] def_in_a = 4'h0;
  logic [3:0] def_in_b = 4'h0;
  wire [3:0] def_y2;
  ansi_default u_ansi_def_ovr (
    .a(def_in_a),
    .b(def_in_b),
    .y(def_y2),
    // verilator lint_off PINCONNECTEMPTY
    .c()
    // verilator lint_on PINCONNECTEMPTY
  );

  logic [5:0] prm_in = 6'h0;
  wire [5:0] prm_out;
  ansi_param #(
    .W(6)
  ) u_ansi_param (
    .pi(prm_in),
    .po(prm_out)
  );

  logic [3:0] nr_a = 4'h0;
  logic [3:0] nr_b = 4'h0;
  wire [3:0] nr_oa;
  wire [3:0] nr_ob;
  nansi_rename u_nansi_rename (
    .ai_rename(nr_a),
    .bi_rename(nr_b),
    .ao_rename(nr_oa),
    .bo_rename(nr_ob)
  );

  wire [3:0] sh_out;
  nansi_shadow u_nansi_shadow (
    .a(nr_a),
    .y(sh_out)
  );

  wire [3:0] ns_o0;
  wire [3:0] ns_o1;
  nansi_split u_nansi_split (
    sp_i0,
    sp_i1,
    ns_o0,
    ns_o1
  );

  logic [1:0] ps_hi = 2'd0;
  logic [1:0] ps_lo = 2'd0;
  wire [3:0] ps_out;
  nansi_partsel u_nansi_partsel (
    ps_hi,
    ps_lo,
    ps_out
  );

  wire [3:0] nc_out;
  nansi_concat u_nansi_concat (
    {ps_hi, ps_lo},
    nc_out
  );

  wire [3:0] ncn_out;
  nansi_concat_named u_nansi_concat_named (
    .abi({ps_hi, ps_lo}),
    .abo(ncn_out)
  );

  wire [3:0] emp_out;
  nansi_empty u_nansi_empty (
    .a(nr_a),
    // verilator lint_off PINCONNECTEMPTY
    .c(),
    // verilator lint_on PINCONNECTEMPTY
    .y(emp_out)
  );

  wire [3:0] same_out;
  nansi_same_input u_nansi_same (
    .p1(nr_a),
    .p2(nr_a),
    .y(same_out)
  );

  // Bidir via feedthrough tests
  logic via_drv_a = 1'b0;
  logic via_oe_a = 1'b0;
  logic via_drv_b = 1'b0;
  logic via_oe_b = 1'b0;
  wire via_pad_a;
  wire via_pad_b;
  assign via_pad_a = via_oe_a ? via_drv_a : 1'bz;
  assign via_pad_b = via_oe_b ? via_drv_b : 1'bz;
  via u_via (
    .a(via_pad_a),
    .b(via_pad_b)
  );

  wire avia_pad_a;
  wire avia_pad_b;
  assign avia_pad_a = via_oe_a ? via_drv_a : 1'bz;
  assign avia_pad_b = via_oe_b ? via_drv_b : 1'bz;
  ansi_via u_ansi_via (
    .a(avia_pad_a),
    .b(avia_pad_b)
  );

  // Pullup + feedthrough
  logic pu_drv_b = 1'b0;
  logic pu_oe_b = 1'b0;
  wire pu_a;
  wire pu_b;
  pullup (pu_a);
  assign pu_b = pu_oe_b ? pu_drv_b : 1'bz;
  via u_via_pu (
    .a(pu_a),
    .b(pu_b)
  );

  // Chained via instances
  logic ch_d0 = 1'b0;
  logic ch_oe0 = 1'b0;
  logic ch_d2 = 1'b0;
  logic ch_oe2 = 1'b0;
  wire ch0;
  wire ch1;
  wire ch2;
  assign ch0 = ch_oe0 ? ch_d0 : 1'bz;
  assign ch2 = ch_oe2 ? ch_d2 : 1'bz;
  via u_ch1 (
    .a(ch0),
    .b(ch1)
  );
  via u_ch2 (
    .a(ch1),
    .b(ch2)
  );

  // Sliced and concatenated inout ports
  logic [3:0] vs_dlo = 4'h0;
  logic [3:0] vs_dhi = 4'h0;
  wire [3:0] vs_lo = vs_dlo;
  wire [3:0] vs_hi = vs_dhi;
  wire [7:0] vs_obs;
  via_slice #(
    .W(4)
  ) u_via_slice (
    vs_lo,
    vs_hi,
    vs_obs
  );

  logic [7:0] cio_drv = 8'h0;
  wire [7:0] cio_p = cio_drv;
  wire [7:0] cio_obs;
  nansi_concat_io u_concat_io (
    .p(cio_p),
    .obs(cio_obs)
  );

  // Mixed-direction ports
  logic [5:0] mix_in = 6'h0;
  wire [5:0] mix_out;
  nansi_mixed_direction #(
    .W(6)
  ) u_mixed (
    .aio({mix_in, mix_out})
  );

  logic [1:0] m3_in = 2'b0;
  logic [1:0] m3_io_drv = 2'b0;
  wire [1:0] m3_io = m3_io_drv;
  wire [1:0] m3_out;
  nansi_mixed_3 u_mixed_3 (
    .aio({m3_in, m3_io, m3_out})
  );

  logic [1:0] ms_in = 2'b10;
  wire [1:0] ms_out, ms_y;
  nansi_mixed_sel u_mixed_sel (
    {ms_in, ms_out},
    ms_y
  );

  logic [1:0] mms_in = 2'b01;
  wire [1:0] mms_y;
  nansi_multisel u_multisel (
    mms_in,
    mms_y
  );

  wire [3:0] rc_obs;
  ansi_rename_collide u_rename_collide (
    .x(4'hA),
    .obs(rc_obs)
  );
  wire [1:0] ais_hi;
  wire [1:0] ais_lo;
  logic [1:0] ais_obs_hi;
  assign ais_hi = 2'b10;
  ansi_inout_sel_rewrite u_ais (
    .p({ais_hi, ais_lo}),
    .drv_en(cyc != 0),
    .drv_val(2'b01),
    .obs_hi(ais_obs_hi)
  );

  wire [1:0] vts_lo, vts_hi, vts_mid;
  wire [3:0] vts_obs;
  via_tri1_split u_vts (
    .lo(vts_lo),
    .hi(vts_hi),
    .mid(vts_mid),
    .obs(vts_obs)
  );

  // ANSI and non-ANSI ref ports
  int aref_v = 0;
  int aref_obs;
  ansi_ref_port u_ansi_ref (
    .clk(clk),
    .cyc(cyc),
    .rp(aref_v),
    .obs(aref_obs)
  );
  int nref_v = 0;
  int nref_obs;
  nansi_ref_port u_nansi_ref (
    .rp(nref_v),
    .clk(clk),
    .cyc(cyc),
    .obs(nref_obs)
  );

  // Explicit/virtual-interface grammar variants
  port_vif_ifc vif_inst();
  wire logic signed [4:0] agf_sum;
  ansi_grammar_forms u_agf (
    .p_vd(4'd3),
    .p_vi(4'd4),
    .p_sg(1'b1),
    .p_sr(-4'sd2),
    .p_va(vif_inst),
    .p_vb(vif_inst),
    .vc(vif_inst),
    .vd_ifc(vif_inst),
    .sum_o(agf_sum)
  );
  wire logic signed [4:0] agf_null_sum;
  ansi_grammar_forms u_agf_null (
    .p_vd(4'd3),
    .p_vi(4'd4),
    .p_sg(1'b1),
    .p_sr(-4'sd2),
    .p_vb(vif_inst),
    .vc(vif_inst),
    .vd_ifc(vif_inst),
    .sum_o(agf_null_sum)
  );

  // sv-tests scenarios
  wire [3:0] p703_p1;
  wire [3:0] p703_p2;
  int p703_y = 32'h42;
  svt_p703 u_p703 (
    .P1(p703_p1),
    .P2(p703_p2),
    .Y(p703_y),
    .R(8'hA5)
  );

  wire [5:0] mh16_xo;
  svt_mh16 u_mh16 (.x(6'h2A), .y(1'b1), .xo(mh16_xo));
  integer mh17_xo;
  svt_mh17 u_mh17 (.x(10), .y(1'b1), .xo(mh17_xo));
  wire mh18_x;
  svt_mh18 u_mh18 (.x(mh18_x), .y(1'b0));
  wire signed [5:0] mh19_x;
  integer mh19_y;
  svt_mh19 u_mh19 (.x(mh19_x), .y(mh19_y));
  logic [5:0] mh20_x = 6'h12;
  logic [5:0] mh20_y = 6'h05;
  wire [5:0] mh20_xo;
  svt_mh20 u_mh20 (.x(mh20_x), .y(mh20_y), .xo(mh20_xo));
  logic mh21_x [5:0];
  logic mh21_y = 1'b1;
  initial mh21_x[0] = 1'b0;
  wire mh21_xo;
  svt_mh21 u_mh21 (.x(mh21_x), .y(mh21_y), .xo(mh21_xo));
  integer mh22_po;
  svt_mh22 u_mh22 (.p_a(100), .p_b(6'd15), .p_c(1'b1), .po(mh22_po));

  wire [3:0] c82_yo;
  // verilator lint_off PINMISSING
  svt_contrib_trail u_c82 (c82_yo, 4'h9);
  // verilator lint_on PINMISSING
  wire [2:0] pr377_y;
  svt_pr377 u_pr377 (in_a1, in_b1, 1'b1, pr377_y);
  wire [6:0] pr319_obs;
  svt_pr3197917 u_pr319 (4'hB, 3'h5, pr319_obs);

  logic iod_drv = 1'b0;
  wire iod_w1;
  wire iod_w2;
  assign iod_w1 = cyc[0] ? iod_drv : 1'bz;
  assign iod_w2 = !cyc[0] ? ~iod_drv : 1'bz;
  svt_inout_dup u_iod (iod_w1, iod_w2);

  always @(posedge clk) begin
    cyc <= cyc + 1;
    in_a1 <= cyc[0];
    in_b1 <= cyc[1];
    sp_i0 <= cyc[3:0];
    sp_i1 <= cyc[3:0] ^ 4'hA;
    def_in_a <= cyc[3:0];
    def_in_b <= cyc[3:0] ^ 4'h3;
    prm_in <= cyc[5:0];
    nr_a <= cyc[3:0];
    nr_b <= cyc[3:0] + 4'd5;
    ps_hi <= cyc[3:2];
    ps_lo <= cyc[1:0];
    vs_dlo <= cyc[3:0];
    vs_dhi <= cyc[3:0] ^ 4'h7;
    cio_drv <= {cyc[3:0], cyc[3:0] ^ 4'hF};
    mix_in <= cyc[5:0] ^ 6'h2A;
    m3_in <= cyc[1:0];
    m3_io_drv <= cyc[3:2];

    if (cyc == 0) begin
      // Drive a=0 -> b
      via_oe_a <= 1'b1;
      via_drv_a <= 1'b0;
      via_oe_b <= 1'b0;
      via_drv_b <= 1'b0;
      pu_oe_b <= 1'b0;
      pu_drv_b <= 1'b0;
      ch_oe0 <= 1'b1;
      ch_d0 <= 1'b0;
      ch_oe2 <= 1'b0;
      ch_d2 <= 1'b0;
    end else if (cyc == 1) begin
      `checkh(via_pad_a, 1'b0)
      `checkh(via_pad_b, 1'b0)
      `checkh(avia_pad_a, 1'b0)
      `checkh(avia_pad_b, 1'b0)
      `checkh(pu_a, 1'b1)
      `checkh(ch0, 1'b0)
      `checkh(ch2, 1'b0)
      // Drive a=1 -> b
      via_drv_a <= 1'b1;
      pu_oe_b <= 1'b1;
      pu_drv_b <= 1'b0;
      ch_d0 <= 1'b1;
    end else if (cyc == 2) begin
      `checkh(via_pad_a, 1'b1)
      `checkh(via_pad_b, 1'b1)
      `checkh(avia_pad_a, 1'b1)
      `checkh(avia_pad_b, 1'b1)
      `checkh(pu_a, 1'b0)
      `checkh(ch0, 1'b1)
      `checkh(ch2, 1'b1)
      // Drive a 1 -> 0 transition while oe_a=1, oe_b=0 (no self-echo latch)
      via_drv_a <= 1'b0;
      pu_oe_b <= 1'b0;
      ch_d0 <= 1'b0;
    end else if (cyc == 3) begin
      aref_v <= 32'h5678;
      nref_v <= 32'hEF01;
      `checkh(via_pad_a, 1'b0)
      `checkh(via_pad_b, 1'b0)
      `checkh(avia_pad_a, 1'b0)
      `checkh(avia_pad_b, 1'b0)
      `checkh(pu_a, 1'b1)
      `checkh(ch0, 1'b0)
      `checkh(ch2, 1'b0)
      // Reverse direction: b=1 -> a
      via_oe_a <= 1'b0;
      via_oe_b <= 1'b1;
      via_drv_b <= 1'b1;
      ch_oe0 <= 1'b0;
      ch_oe2 <= 1'b1;
      ch_d2 <= 1'b1;
    end else if (cyc == 4) begin
      `checkh(via_pad_a, 1'b1)
      `checkh(via_pad_b, 1'b1)
      `checkh(avia_pad_a, 1'b1)
      `checkh(avia_pad_b, 1'b1)
      `checkh(ch0, 1'b1)
      `checkh(ch2, 1'b1)
      // Reverse 1 -> 0 transition + simultaneous drive 1->0 test
      via_oe_a <= 1'b1;
      via_drv_a <= 1'b1;
      via_drv_b <= 1'b0;
      ch_d2 <= 1'b0;
    end else if (cyc == 5) begin
      `checkh(via_pad_a, 1'b1)
      `checkh(via_pad_b, 1'b1)
      `checkh(ch0, 1'b0)
      `checkh(ch2, 1'b0)
      // Drop a from 1 to 0 while both oe_a=1 and oe_b=1 (must clear cleanly to 0)
      via_drv_a <= 1'b0;
    end else if (cyc == 6) begin
      `checkh(via_pad_a, 1'b0)
      `checkh(via_pad_b, 1'b0)
      `checkh(avia_pad_a, 1'b0)
      `checkh(avia_pad_b, 1'b0)
    end

    if (cyc >= 1 && cyc <= 10) begin
      `checkh(out_a1, ~in_a1)
      `checkh(out_b1, in_b1)
      `checkh(sp_o0, sp_i1)
      `checkh(sp_o1, sp_i0)
      `checkh(def_y1, 4'hF)
      `checkh(def_y2, def_in_a ^ def_in_b)
      `checkh(prm_out, prm_in + 6'd1)
      `checkh(nr_oa, nr_a + nr_b)
      `checkh(nr_ob, nr_a ^ nr_b)
      `checkh(sh_out, nr_a + 4'd3)
      `checkh(ns_o0, ~sp_i0)
      `checkh(ns_o1, sp_i1 ^ 4'h5)
      `checkh(ps_out, {ps_lo, ps_hi})
      `checkh(nc_out, {~ps_hi, ps_lo + 2'd1})
      `checkh(ncn_out, {ps_hi ^ ps_lo, ~ps_lo})
      `checkh(emp_out, nr_a ^ 4'hC)
      `checkh(same_out, nr_a)
      `checkh(vs_obs, {vs_hi, vs_lo})
      `checkh(cio_obs, cio_p)
      `checkh(mix_out, ~mix_in)
      `checkh(m3_out, m3_in ^ m3_io_drv)
      `checkh(agf_sum, 5'd8)
      `checkh(agf_null_sum, 5'd4)
      `checkh(p703_p1, 4'h5)
      `checkh(p703_p2, 4'hA)
      `checkh(p703_y, 32'h42)
      `checkh(mh16_xo, 6'h15)
      `checkh(mh17_xo, 11)
      `checkh(mh18_x, 1'b1)
      `checkh(mh19_x, -6'sd5)
      `checkh(mh20_xo, 6'h17)
      `checkh(mh21_xo, 1'b1)
      `checkh(mh22_po, 116)
      `checkh(c82_yo, 4'h9)
      `checkh(pr377_y, {1'b1, in_b1, in_a1})
      `checkh(pr319_obs, {4'hB, 3'h5})
      `checkh(iod_w1, iod_w2)
      `checkh(ms_out, ~ms_in)
      `checkh(ms_y, ms_in)
      `checkh(mms_y, mms_in)
      `checkh(rc_obs, 4'hC)
      `checkh(vts_obs, 4'hF)
      `checkh(vts_mid, 2'h3)
    end
    if (cyc == 2) begin
      `checkh(aref_v, 32'h1234)
      `checkh(aref_obs, 32'h1234)
      `checkh(ais_lo, 2'b01)
      `checkh(ais_obs_hi, 2'b10)
    end
    if (cyc == 3) begin
      `checkh(nref_v, 32'hABCD)
      `checkh(nref_obs, 32'hABCD)
    end

    if (cyc == 11) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
