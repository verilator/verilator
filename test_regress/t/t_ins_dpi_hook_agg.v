// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Aggregate targets: struct members, array elements and whole aggregates. While
// 20 <= $time < 50 (the clock edges at 25, 35 and 45), every read of a bound target sees its
// value XOR the mask of its slot. Fault-free copies give the expected values.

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
  logic [2:0] a;
  logic [4:0] b;
} nib_t;
typedef struct {
  logic [7:0] x;
  logic [7:0] y;
} pair_t;
typedef struct packed {
  logic [3:0] a;
  logic [7:0] b;
} pst_t;
typedef struct packed {
  logic [7:0] mem2;
  logic [7:0] sum;
  pst_t s;
  logic [3:0] sa;
  logic [15:0] p;
  logic [15:0] p2;
  logic [7:0] w0;
  logic [7:0] w1;
} view_t;

module sub_view (
    input logic clk,
    input int cyc,
    output view_t o,
    output view_t o_r
);
  logic [7:0] mem[4], mem_r[4];
  pst_t s, s_r;
  pair_t p, p_r;
  logic [7:0] w[2], w_r[2];
  logic [7:0] mem2[4];
  pair_t p2;
  logic [7:0] w2[2];
  function automatic logic [7:0] sum4(input logic [7:0] v[4]);
    return v[0] + v[1] + v[2] + v[3];
  endfunction
  function automatic logic [15:0] pk(input pair_t v);
    return {v.x, v.y};
  endfunction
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
    w[cyc[0]] <= 8'h30 + cyc[7:0];
    w_r[cyc[0]] <= 8'h30 + cyc[7:0];
  end
  always @(posedge clk)
    if (cyc > 0) `checkh(pk(p), pk(p_r) ^ (pkg::active() ? 16'hc33c : 16'h0));
  assign o_r = '{
          mem2: mem_r[1],
          sum: sum4(mem_r),
          s: s_r,
          sa: s_r.a,
          p: pk(p_r),
          p2: pk(p_r),
          w0: w_r[0],
          w1: w_r[1]
      };
  assign mem2 = mem;
  assign p2 = p;
  assign w2 = w;
  assign o.mem2 = mem2[1];
  assign o.sum = sum4(mem);
  assign o.s = s;
  assign o.sa = s.a;
  assign o.p = pk(p);
  assign o.p2 = {p2.x, p2.y};
  assign o.w0 = w2[0];
  assign o.w1 = w2[1];
endmodule

module sub_elem (
    input logic [7:0] a,
    output logic [7:0] q
);
  logic [7:0] mem[4];
  always_comb for (int k = 0; k < 4; k++) mem[k] = a + 8'(k);
  assign q = mem[2];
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

  // Test: members of an unpacked struct: one member (sm1.a), both members with their own
  // callbacks (sm2.a, sm2.b), and the whole struct (sm3)
  typedef struct {
    logic [6:0] a;
    logic [14:0] b;
  } ab_t;
  ab_t sm1, sm2, sm3, smr;
  always @(posedge clk) begin
    if (cyc > 0) begin
      `checkh(sm1.a, smr.a ^ (active() ? 7'h55 : 7'h0));
      `checkh(sm1.b, smr.b);
      `checkh(sm2.a, smr.a ^ (active() ? 7'h2a : 7'h0));
      `checkh(sm2.b, smr.b ^ (active() ? 15'h1234 : 15'h0));
      `checkh({sm3.a, sm3.b}, {smr.a, smr.b} ^ (active() ? 22'h2a1234 : 22'h0));
    end
    sm1 <= '{7'(cyc), 15'(cyc * 3)};
    sm2 <= '{7'(cyc), 15'(cyc * 3)};
    sm3 <= '{7'(cyc), 15'(cyc * 3)};
    smr <= '{7'(cyc), 15'(cyc * 3)};
  end

  // Test: leaves reached through an element and a member step (nb[1].a, box.arr[1]), a member
  // next to a clock member (cs.d, accumulated into acc), and a packed struct member read
  // through a continuous assignment (pu.hi)
  typedef struct {logic [7:0] arr[2];} box_t;
  typedef struct {
    logic c;
    logic [7:0] d;
  } clkd_t;
  typedef struct packed {
    logic [7:0] hi;
    logic [7:0] lo;
  } hilo_t;
  nib_t nb[2], nbr[2];
  box_t box, boxr;
  clkd_t cs = '{c: 1'b0, d: 8'h01};
  logic [7:0] dr = 8'h01;
  logic [7:0] acc = 0, accr = 0;
  hilo_t pu = '0, pur = '0;
  logic [7:0] obs_hi, obs_lo;
  assign obs_hi = pu.hi;
  assign obs_lo = pu.lo;
  always #5 cs.c = ~cs.c;
  always @(posedge cs.c) begin
    if (cyc > 0) begin
      `checkh(nb[1].a, nbr[1].a ^ (active() ? 3'h5 : 3'h0));
      `checkh(nb[1].b, nbr[1].b);
      `checkh(nb[0], nbr[0]);
      `checkh(box.arr[1], boxr.arr[1] ^ (active() ? 8'he7 : 8'h0));
      `checkh(box.arr[0], boxr.arr[0]);
      `checkh(cs.d, dr ^ (active() ? 8'h0f : 8'h0));
      `checkh(acc, accr);
      `checkh(obs_hi, pur.hi ^ (active() ? 8'h3c : 8'h0));
      `checkh(obs_lo, pur.lo);
    end
    nb <= '{8'(cyc * 5), 8'(cyc * 7)};
    nbr <= '{8'(cyc * 5), 8'(cyc * 7)};
    box.arr <= '{8'h56 + 8'(cyc), 8'h70 + 8'(cyc)};
    boxr.arr <= '{8'h56 + 8'(cyc), 8'h70 + 8'(cyc)};
    cs.d <= 8'(cyc + 1);
    dr <= 8'(cyc + 1);
    acc <= acc + cs.d;
    accr <= accr + (dr ^ (active() ? 8'h0f : 8'h0));
    pu <= {8'h10 + 8'(cyc), 8'h20 + 8'(cyc * 3)};
    pur <= {8'h10 + 8'(cyc), 8'h20 + 8'(cyc * 3)};
  end

  // Test: whole aggregates read through non-constant indices: a 2-D array (m2[i][j]), a struct
  // holding a packed struct (mx), an element read through an index with a side effect
  // (rf[nexti()]), and an array of structs read into a register (aos[i].y)
  typedef struct {
    nib_t n;
    logic [7:0] z;
  } mix_t;
  logic [7:0] m2[2][3];
  mix_t mx, mxr;
  logic [7:0] rf[4], rfr[4];
  logic [7:0] rf_v;
  int calls = 0;
  int reads = 0;
  pair_t aos[2], aosr[2];
  logic [7:0] rd, rdr;
  logic i;
  logic [1:0] j;
  function automatic int nexti();
    calls++;
    return 2;
  endfunction
  initial for (int a = 0; a < 2; a++) for (int b = 0; b < 3; b++) m2[a][b] = 8'(16 * a + b);
  assign i = cyc[0];
  assign j = 2'(cyc % 3);
  always @(posedge clk) begin
    if (cyc > 0) begin
      `checkh(m2[i][j], 8'(16 * i + j) ^ (active() ? 8'(3 * i + j + 1) : 8'h0));
      `checkh(mx.n, mxr.n ^ (active() ? 8'hab : 8'h0));
      `checkh(mx.z, mxr.z ^ (active() ? 8'h12 : 8'h0));
      rf_v = rf[nexti()];
      reads++;
      `checkh(rf_v, rfr[2] ^ (active() ? 8'h8c : 8'h0));
      `checkh(calls, reads);
      `checkh(rf[1], rfr[1]);
      `checkh(rf[3], rfr[3]);
      `checkh(rd, rdr);
      `checkh(aos[0].x, aosr[0].x ^ (active() ? 8'h01 : 8'h0));
      `checkh(aos[1].y, aosr[1].y ^ (active() ? 8'h04 : 8'h0));
    end
    mx <= '{nib_t'(cyc * 9), 8'h60 + 8'(cyc)};
    mxr <= '{nib_t'(cyc * 9), 8'h60 + 8'(cyc)};
    rf[cyc % 4] <= 8'h40 + 8'(cyc);
    rfr[cyc % 4] <= 8'h40 + 8'(cyc);
    aos[i] <= '{8'(cyc * 3), 8'(cyc * 5)};
    aosr[i] <= '{8'(cyc * 3), 8'(cyc * 5)};
    rd <= aos[i].y;
    rdr <= aosr[i].y ^ (active() ? (i ? 8'h04 : 8'h02) : 8'h0);
  end

  // Test: aggregates of a submodule read as a whole: through copies, as function arguments,
  // next to an unhooked member, and through a hierarchical reference. The submodule gives the
  // fault-free values in o_r.
  view_t uo, uo_r;
  sub_view u (
      .clk(clk),
      .cyc(cyc),
      .o(uo),
      .o_r(uo_r)
  );
  always @(posedge clk) begin
    if (cyc > 0) begin
      `checkh(uo.mem2, uo_r.mem2 ^ (active() ? 8'h5a : 8'h0));
      `checkh(uo.sum, uo_r.sum - uo_r.mem2 + (uo_r.mem2 ^ (active() ? 8'h5a : 8'h0)));
      `checkh(uo.s, uo_r.s ^ (active() ? 12'h0a5 : 12'h0));
      `checkh(uo.sa, uo_r.sa);
      `checkh(u.s, uo_r.s ^ (active() ? 12'h0a5 : 12'h0));
      `checkh(uo.p, uo_r.p ^ (active() ? 16'hc33c : 16'h0));
      `checkh(uo.p2, uo_r.p2 ^ (active() ? 16'hc33c : 16'h0));
      `checkh({uo.w0, uo.w1}, {uo_r.w0, uo_r.w1} ^ (active() ? 16'h9612 : 16'h0));
    end
  end

  // Test: unpacked arrays: a whole array read through a non-constant index (mem[addr]), an
  // element driven and read in its own module (se.mem[2]), and elements of an ascending
  // (up[5]) and a descending (dn[6]) range
  logic [7:0] mem[4], memr[4];
  logic [1:0] addr = 0;
  logic [7:0] mrd, mrdr;
  logic [7:0] q;
  sub_elem se (
      .a(8'(cyc)),
      .q(q)
  );
  logic [7:0] up[4:7];
  logic [7:0] dn[7:4];
  logic [2:0] e;
  initial
    for (int k = 4; k <= 7; k++) begin
      up[k] = 8'(k * 16);
      dn[k] = 8'(k * 16 + 1);
    end
  assign e = 3'(4 + cyc % 4);
  always @(posedge clk) begin
    if (cyc > 0) begin
      `checkh(mrd, mrdr);
      `checkh(mem[1], memr[1] ^ (active() ? 8'h02 : 8'h0));
      `checkh(mem[3], memr[3] ^ (active() ? 8'h04 : 8'h0));
      `checkh(q, 8'(cyc + 2) ^ (active() ? 8'h33 : 8'h0));
      `checkh(up[5], 8'h50 ^ (active() ? 8'h5a : 8'h0));
      `checkh(up[6], 8'h60);
      `checkh(dn[5], 8'h51);
      `checkh(dn[6], 8'h61 ^ (active() ? 8'h3c : 8'h0));
      `checkh(up[e], 8'(e * 16) ^ (e == 5 && active() ? 8'h5a : 8'h0));
      `checkh(dn[e], 8'(e * 16 + 1) ^ (e == 6 && active() ? 8'h3c : 8'h0));
    end
    mem[cyc % 4] <= 8'(cyc * 5);
    memr[cyc % 4] <= 8'(cyc * 5);
    addr <= addr + 2'd1;
    mrd <= mem[addr];
    mrdr <= memr[addr] ^ (active() ? 8'(addr + 1) : 8'h0);
  end
endmodule
