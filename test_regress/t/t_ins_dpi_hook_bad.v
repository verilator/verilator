// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Targets that cannot be hooked: t_ins_dpi_hook_bad.vlt names illegal targets and callbacks,
// t_ins_dpi_hook_unsup.vlt names targets that are not supported

class cls_t;
  int v;
endclass

typedef struct {
  logic [7:0] a;
  logic [7:0] b;
} pair_t;

typedef struct packed {
  logic [7:0] a;
  logic [7:0] b;
} ppair_t;

typedef struct {
  logic [7:0] b;
  int w[*];
} ws_t;

typedef struct {
  string t;
  real r;
  logic [7:0] b;
} mixed_t;

interface simple_if;
  logic [7:0] data;
  pair_t us;
  real rv;
  int seed;
endinterface

interface pair_if;
  ppair_t p;
endinterface

interface clk_if;
  logic c;
endinterface

module leaf (
    input logic [7:0] i,
    output logic [7:0] o
);
  logic [7:0] sig;
  assign sig = i + 8'h01;
  assign o = sig;
endmodule

module wrap (
    input logic [7:0] i,
    output logic [7:0] o
);
  leaf l (
      .i(i),
      .o(o)
  );
endmodule

module pair_prod (
    pair_if b
);
  always_comb b.p = {8'h10, 8'h20};
endmodule

module cbs (
    input logic clk
);
  logic [7:0] narrow = 0;
  logic [127:0] wide = 0;
  logic [7:0] v = 0;
  logic [7:0] o = 0;
  function automatic logic [7:0] cb(input logic [7:0] x);
    return x + 8'h01;
  endfunction
  always @(posedge clk) begin
    narrow <= narrow + 1;
    wide <= wide + 1;
    v <= cb(v);
    o <= o ^ 8'h55;
  end
endmodule

module module_a (
    input logic clk,
    input logic [7:0] in1,
    input logic [7:0] in2,
    output logic [7:0] out,
    output logic [7:0] outq
);
  logic [7:0] sum;
  assign sum = in1 + in2;
  always @(sum or in2) out = sum ^ in2;
  always_ff @(posedge clk) outq <= in1;
endmodule

module ticker (
    input logic clk
);
  logic tick = 1'b0;
  always_ff @(posedge clk) tick <= ~tick;
endmodule

module ifc_user (
    clk_if b,
    output logic [7:0] n
);
  always_ff @(posedge b.c) n <= n + 8'd1;
endmodule

module t;
  logic clk = 0;
  always #5 clk = ~clk;

  // Callbacks: one name for two widths (narrow, wide), the name of a function of the module
  // (v), and two callbacks for one target (o)
  cbs cbm (.clk(clk));

  // Interface signals: a missing signal (bi1), an unpacked struct (bi2), a real (bi3), and a
  // signal passed by reference (bi4)
  int r = 0;
  simple_if bi1 ();
  simple_if bi2 ();
  simple_if bi3 ();
  simple_if bi4 ();
  always @(posedge clk) r <= $random(bi4.seed);
  initial begin
    bi1.data = 8'h01;
    bi2.us.a = 8'h02;
    bi3.rv = 1.5;
  end

  // Paths: arrayed instances (u), a module hierarchy (w), a member of an interface signal
  // (bi.p), a primitive (ud), member and index steps that do not fit the type (s, na, v, mr),
  // and a member of a variable in a generate block (g[0].gs)
  logic [15:0] iv = 16'h2010;
  logic [15:0] ov;
  /* verilator lint_off ASCRANGE */
  leaf u[2] (
      .i(iv),
      .o(ov)
  );
  /* verilator lint_on ASCRANGE */
  logic [7:0] wo;
  wrap w (
      .i(iv[7:0]),
      .o(wo)
  );
  pair_if bi ();
  pair_prod pr (.b(bi));
  logic uq;
  udp_xor ud (uq, iv[0], iv[1]);
  typedef struct {
    logic [7:0] arr[2];
    logic [7:0] b;
  } box_t;
  typedef struct packed {
    logic [3:0] a;
    logic [3:0] b;
  } nib_t;
  box_t s;
  nib_t na[2];
  logic [7:0] v;
  for (genvar i = 0; i < 1; ++i) begin : g
    box_t gs;
  end
  logic [7:0] mr[4:7];
  initial begin
    s.arr[0] = 8'h12;
    s.b = 8'h34;
    na[0] = 8'h56;
    v = 8'h78;
    g[0].gs.b = 8'h9a;
  end

  // Clocks: a clock port (a1.clk), a signal read in an event control without an edge
  // (a1.sum), clocks in a struct (cs, cs.c, pk.c) and in an array (ck2[0]), a clock in another
  // module (tk.tick) and in an interface (ci.c)
  typedef struct {
    logic c;
    logic [7:0] d;
  } clkd_t;
  logic [7:0] in1 = 8'h11;
  logic [7:0] in2 = 8'h22;
  logic [7:0] out, outq;
  clkd_t cs;
  logic ck2[2];
  struct packed {
    logic c;
    logic [6:0] b;
  } pk;
  logic [7:0] acc = 0;
  logic [7:0] acc2 = 0;
  logic [7:0] acc3 = 0;
  logic [7:0] n;
  clk_if ci ();
  module_a a1 (
      .clk(clk),
      .in1(in1),
      .in2(in2),
      .out(out),
      .outq(outq)
  );
  always @(posedge cs.c) acc <= acc + cs.d;
  always @(posedge ck2[0] or posedge pk.c) acc2 <= acc2 + 8'(pk.b);
  ticker tk (.clk(clk));
  always @(posedge tk.tick) acc3 <= acc3 + 8'd1;
  assign ci.c = clk;
  ifc_user iu (
      .b(ci),
      .n(n)
  );

  // Types: no bit vector (ch, q, wa, mws, warr, m, mw, rs), and too many leaves (bigmem)
  cls_t ch;
  int q[$];
  int wa[*];
  ws_t mws;
  int warr[2][*];
  mixed_t m;
  mixed_t mw;
  real rs[2];
  logic [7:0] bigmem[512];
  initial begin
    q.push_back(1);
    wa[3] = 2;
    mws.b = 8'h01;
    mws.w[1] = 3;
    warr[1][2] = 4;
    m.t = "ab";
    m.r = 1.5;
    mw.b = 8'h02;
    rs[0] = 2.5;
    bigmem[0] = 8'h03;
  end
endmodule

primitive udp_xor(output q, input a, input b);
  table
    0 0 : 0;
    0 1 : 1;
    1 0 : 1;
    1 1 : 0;
  endtable
endprimitive
