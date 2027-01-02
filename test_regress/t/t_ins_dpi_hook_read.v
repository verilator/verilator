// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Reads of hooked targets: through non-constant indices, at every operand position, and
// through cross-module references. While 20 <= $time < 50 (the clock edges at 25, 35 and
// 45), every read of a bound target sees its value XOR the mask of its slot. Fault-free
// copies give the expected values.

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

package pkg;
  function automatic bit active();
    return $time >= 20 && $time < 50;
  endfunction
endpackage

typedef struct packed {
  logic [3:0] a;
  logic [7:0] b;
} pst_t;
typedef struct {
  logic [7:0] x;
  logic [7:0] y;
} pair_t;

module regfile (
    input logic clk,
    input logic [2:0] wa,
    input logic [6:0] wd,
    input logic [2:0] ra1,
    input logic [1:0] ra2,
    output logic [6:0] rd1,
    output logic [6:0] rd2,
    output logic [6:0] rd5,
    output logic [6:0] rd6,
    output logic [5:0] rdw
);
  logic [6:0] rf[8], rf_r[8];
  logic [5:0] wm[4], wm_r[4];
  initial
    for (int i = 0; i < 8; i++) begin
      rf[i] = 7'(i * 9);
      rf_r[i] = 7'(i * 9);
    end
  initial
    for (int i = 0; i < 4; i++) begin
      wm[i] = 6'(i * 5);
      wm_r[i] = 6'(i * 5);
    end
  always @(posedge clk) begin
    rf[wa] <= wd;
    rf_r[wa] <= wd;
    wm[wa[1:0]] <= ~wd[5:0];
    wm_r[wa[1:0]] <= ~wd[5:0];
  end
  assign rd1 = rf[ra1];
  /* verilator lint_off WIDTHEXPAND */
  assign rd2 = rf[ra2];
  /* verilator lint_on WIDTHEXPAND */
  assign rd5 = rf[5];
  assign rd6 = rf[6];
  assign rdw = wm[ra2];
endmodule

module sub_fn (
    input logic [7:0] a,
    output logic [7:0] q
);
  logic [7:0] val;
  function automatic logic [7:0] scale(input logic [7:0] val);
    return val << 1;
  endfunction
  assign val = a + 8'd1;
  assign q = scale(val);
endmodule

module leaf (
    input logic [7:0] i,
    output logic [7:0] o
);
  logic [7:0] sig;
  logic [7:0] other;
  assign sig = i + 8'h01;
  assign other = i + 8'h02;
  assign o = sig;
endmodule

module mid (
    input logic [7:0] i,
    output logic [7:0] o
);
  leaf u (
      .i(i),
      .o(o)
  );
endmodule

module sub_xmr (
    input logic [7:0] iv,
    output logic [7:0] in_elem,
    output logic [7:0] in_member
);
  typedef struct {
    logic [7:0] a;
    logic [7:0] b;
  } ab_t;
  logic [7:0] mem[4];
  ab_t st;
  always_comb begin
    mem[0] = iv;
    mem[1] = iv + 8'h1;
    mem[2] = iv + 8'h2;
    mem[3] = iv + 8'h3;
    st.a = iv + 8'h4;
    st.b = iv + 8'h5;
  end
  assign in_elem = mem[2];
  assign in_member = st.a;
endmodule

module sub_agg (
    input logic clk,
    input int cyc
);
  logic [7:0] mem[4], mem_r[4];
  pst_t s, s_r;
  pair_t p, p_r;
  initial
    for (int i = 0; i < 4; i++) begin
      mem[i] = 0;
      mem_r[i] = 0;
    end
  always @(posedge clk) begin
    mem[cyc[1:0]] <= 8'h40 + cyc[7:0];
    mem_r[cyc[1:0]] <= 8'h40 + cyc[7:0];
    s <= {cyc[3:0], 8'h80 + cyc[7:0]};
    s_r <= {cyc[3:0], 8'h80 + cyc[7:0]};
    p.x <= 8'h10 + cyc[7:0];
    p.y <= 8'h20 + cyc[7:0];
    p_r <= '{8'h10 + cyc[7:0], 8'h20 + cyc[7:0]};
  end
endmodule

module t;
  import pkg::*;

  logic clk = 0;
  int cyc = 0;

  always #5 clk = ~clk;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 7) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  // Test: elements (rf[5], rf[6]) and a whole array (wm) read through non-constant indices,
  // including a narrower index (ra2) and a cross-module reference (rfu.rf[rax]), while writes
  // through a non-constant index (wa) update them
  logic [2:0] wa, ra1, rax;
  logic [1:0] ra2;
  logic [6:0] wd, rd1, rd2, rd5, rd6, o_rfx;
  logic [5:0] rdw;
  assign wa = 3'(cyc + 2);
  assign wd = 7'h50 + 7'(cyc);
  assign ra1 = 3'(cyc + 3);
  assign ra2 = cyc[1:0];
  assign rax = 3'(8 - cyc);
  regfile rfu (
      .clk(clk),
      .wa(wa),
      .wd(wd),
      .ra1(ra1),
      .ra2(ra2),
      .rd1(rd1),
      .rd2(rd2),
      .rd5(rd5),
      .rd6(rd6),
      .rdw(rdw)
  );
  assign o_rfx = rfu.rf[rax];
  function automatic logic [6:0] rf_exp(logic [2:0] k);
    return rfu.rf_r[k] ^ (active() ? (k == 5 ? 7'h5a : k == 6 ? 7'h3c : 7'h0) : 7'h0);
  endfunction
  function automatic logic [5:0] wm_exp(logic [1:0] k);
    return rfu.wm_r[k] ^ (active() ? 6'(17 * (k + 1)) : 6'h0);
  endfunction
  always @(posedge clk) begin
    if (cyc > 0) begin
      `checkh(rd1, rf_exp(ra1));
      `checkh(rd2, rf_exp(3'(ra2)));
      `checkh(rd5, rf_exp(5));
      `checkh(rd6, rf_exp(6));
      `checkh(o_rfx, rf_exp(rax));
      `checkh(rdw, wm_exp(ra2));
    end
  end

  // Test: a target read at every operand position (tv), a target driven by an always_comb
  // block and read through a continuous assignment (v), and a target named like a function
  // argument (sf.val)
  logic [7:0] tv = 0, tvr = 0;
  logic [7:0] tve;
  logic [7:0] r = 0;
  logic [7:0] mem[4], memr[4];
  logic [7:0] o_alone, o_left, o_right, o_nested, o_func, o_comb;
  logic [7:0] a = 0;
  logic [7:0] v, q;
  logic [7:0] fa = 8'd3, fq;
  function automatic logic [7:0] sub8(input logic [7:0] a, input logic [7:0] b);
    return a - b;
  endfunction
  initial
    for (int i = 0; i < 4; i++) begin
      mem[i] = 0;
      memr[i] = 0;
    end
  assign o_alone = tv;
  assign o_left = tv ^ r;
  assign o_right = r ^ tv;
  assign o_nested = (r + 8'd1) ^ (8'h0f & tv);
  assign o_func = sub8(r, tv);
  always_comb o_comb = r + tv;
  always_comb v = a + 8'd2;
  assign q = v;
  sub_fn sf (
      .a(fa),
      .q(fq)
  );
  always @(posedge clk) begin
    tve = tvr ^ (active() ? 8'ha5 : 8'h0);
    if (cyc > 0) begin
      `checkh(o_alone, tve);
      `checkh(o_left, tve ^ r);
      `checkh(o_right, r ^ tve);
      `checkh(o_nested, (r + 8'd1) ^ (8'h0f & tve));
      `checkh(o_func, r - tve);
      `checkh(o_comb, r + tve);
      for (int k = 0; k < 4; k++) `checkh(mem[k], memr[k]);
      `checkh(q, (a + 8'd2) ^ (active() ? 8'h3c : 8'h0));
      `checkh(fq, 8'(((fa + 8'd1) ^ (active() ? 8'h5a : 8'h0)) << 1));
    end
    tv <= 8'h10 + 8'(cyc);
    tvr <= 8'h10 + 8'(cyc);
    r <= 8'h3c ^ 8'(cyc);
    mem[tv[1:0]] <= 8'ha0 + 8'(cyc);
    memr[tve[1:0]] <= 8'ha0 + 8'(cyc);
    a <= 8'(cyc * 3);
    fa <= fa + 1;
  end

  // Test: targets read through a port and through cross-module references, next to an
  // unhooked neighbor (m.u.other), and an element and a member read inside their module and
  // from outside (s.mem[2], s.st.a)
  logic [7:0] iv;
  logic [7:0] via_port, via_xmr, via_xmr_other;
  logic [7:0] in_elem, in_member, out_elem, out_member;
  assign iv = 8'h10 + 8'(cyc);
  mid m (
      .i(iv),
      .o(via_port)
  );
  assign via_xmr = m.u.sig;
  assign via_xmr_other = m.u.other;
  sub_xmr s (
      .iv(iv),
      .in_elem(in_elem),
      .in_member(in_member)
  );
  assign out_elem = s.mem[2];
  assign out_member = s.st.a;
  always @(posedge clk) begin
    if (cyc > 0) begin
      `checkh(via_port, (iv + 8'h1) ^ (active() ? 8'h96 : 8'h0));
      `checkh(via_xmr, (iv + 8'h1) ^ (active() ? 8'h96 : 8'h0));
      `checkh(via_xmr_other, iv + 8'h2);
      `checkh(in_elem, (iv + 8'h2) ^ (active() ? 8'h69 : 8'h0));
      `checkh(out_elem, (iv + 8'h2) ^ (active() ? 8'h69 : 8'h0));
      `checkh(in_member, (iv + 8'h4) ^ (active() ? 8'hc3 : 8'h0));
      `checkh(out_member, (iv + 8'h4) ^ (active() ? 8'hc3 : 8'h0));
    end
  end

  // Test: whole aggregates and a packed struct member of a submodule read only through
  // cross-module references (ua.mem, ua.s.b next to ua.s.a, ua.p)
  logic [7:0] o_mem1, o_mem2, o_sb, o_px, o_py;
  logic [3:0] o_sa;
  sub_agg ua (
      .clk(clk),
      .cyc(cyc)
  );
  assign o_mem1 = ua.mem[1];
  assign o_mem2 = ua.mem[2];
  assign o_sb = ua.s.b;
  assign o_sa = ua.s.a;
  assign o_px = ua.p.x;
  assign o_py = ua.p.y;
  always @(posedge clk) begin
    if (cyc > 0) begin
      `checkh(o_mem1, ua.mem_r[1] ^ (active() ? 8'h3c : 8'h0));
      `checkh(o_mem2, ua.mem_r[2] ^ (active() ? 8'h96 : 8'h0));
      `checkh(o_sb, ua.s_r.b ^ (active() ? 8'ha5 : 8'h0));
      `checkh(o_sa, ua.s_r.a);
      `checkh(o_px, ua.p_r.x ^ (active() ? 8'hc3 : 8'h0));
      `checkh(o_py, ua.p_r.y ^ (active() ? 8'h3c : 8'h0));
    end
  end
endmodule
