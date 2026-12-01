// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Targets in the design hierarchy: generate blocks, several instances of one module, and one
// instance name at several places. While 20 <= $time < 50 (the clock edges at 25, 35 and 45),
// every read of a bound target sees its value XOR the mask of its slot. Targets that are
// configured but not bound keep their values.

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

package pkg;
  function automatic bit active();
    return $time >= 20 && $time < 50;
  endfunction
endpackage

typedef struct {
  logic [7:0] x;
  logic [7:0] y;
} pair_t;

interface simple_if;
  logic [7:0] data;
endinterface

module producer (
    simple_if b,
    input logic [7:0] val
);
  always_comb b.data = val;
endmodule

module leaf_cell (
    input logic [7:0] i,
    output logic [7:0] o
);
  logic [7:0] mid;
  assign mid = i + 8'h01;
  assign o = mid;
endmodule

module sub_r (
    input logic clk,
    output logic [7:0] q
);
  logic [7:0] r = 8'h10;
  always @(posedge clk) r <= r + 1;
  assign q = r;
endmodule

module gen_if (
    input logic clk,
    output logic [7:0] q,
    output logic [7:0] p,
    output logic [7:0] qs,
    output logic [7:0] ps,
    output logic [7:0] qu,
    output logic [7:0] vw
);
  parameter EN = 1;
  logic [7:0] cnt = 8'h10;
  generate
    if (EN) begin : g_en
      logic [7:0] cnt = 8'h10;
      always @(posedge clk) cnt <= cnt + 1;
      assign q = cnt;
    end
    if (!EN) begin : g_off
      logic [7:0] cnt = 8'hff;
      assign q = cnt;
    end
  endgenerate
  generate
    if (EN) begin : g_alt
      logic [7:0] cnt = 8'h40;
      always @(posedge clk) cnt <= cnt + 1;
      assign p = cnt;
    end
  endgenerate
  always @(posedge clk) cnt <= cnt + 1;
  assign qs = cnt;
  generate
    if (1) begin : g_sh
      logic [7:0] cnt = 8'h40;
      always @(posedge clk) cnt <= cnt + 1;
      assign ps = cnt;
    end
  endgenerate
  if (EN)
    sub_r u (
        .clk(clk),
        .q(qu)
    );
  if (EN)
    if (EN) begin : nb
      logic [7:0] w = 8'h50;
      always @(posedge clk) w <= w + 1;
      assign vw = w;
    end
endmodule

module sub_v (
    input logic [7:0] a,
    output logic [7:0] q
);
  logic [7:0] v;
  always_comb v = a + 8'd2;
  assign q = v;
endmodule

module sub_a (
    input logic [7:0] a,
    output logic [7:0] q
);
  logic [7:0] va;
  always_comb va = a + 8'd2;
  assign q = va;
endmodule

module sub_b (
    input logic [7:0] a,
    output logic [7:0] q
);
  logic [7:0] vb;
  always_comb vb = a + 8'd3;
  assign q = vb;
endmodule

module leaf (
    input logic [7:0] i,
    output logic [7:0] o
);
  logic [7:0] sig;
  assign sig = i + 8'h01;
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

module other (
    input logic [7:0] i,
    output logic [7:0] o
);
  leaf u (
      .i(i),
      .o(o)
  );
endmodule

module sub_s (
    input logic clk,
    input logic [7:0] a,
    output logic [7:0] q
);
  function automatic [7:0] dbl(input [7:0] op);
    reg [7:0] tmp;
    begin
      tmp = op << 1;
      dbl = tmp;
    end
  endfunction
  reg [7:0] r;
  logic [7:0] wb;
  logic [7:0] arr[0:0];
  always @(posedge clk) begin
    r <= dbl(a);
    wb <= a;
  end
  assign arr[0] = wb;
  assign q = r ^ arr[0];
endmodule

module t;
  import pkg::*;

  logic clk = 0;
  int cyc = 0;
  logic [7:0] iv;

  always #5 clk = ~clk;

  assign iv = 8'h10 + 8'(cyc);

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 7) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  // Test: targets in generate loops: read directly (lane[0].cnt), read in expressions
  // (lanx[0].cnt), in a nested loop (outer[0].inner[1].cnt), and driven by a continuous
  // assignment (lana[1].cnt)
  logic [7:0] r = 0;
  logic [7:0] o_alone, o_pair, o_right, via_assign;
  for (genvar i = 0; i < 2; i++) begin : lane
    logic [7:0] cnt;
    always @(posedge clk) cnt <= 8'(cyc + i);
  end
  for (genvar i = 0; i < 2; i++) begin : lanx
    logic [7:0] cnt;
    always @(posedge clk) cnt <= 8'(cyc + i);
  end
  for (genvar i = 0; i < 2; i++) begin : outer
    for (genvar j = 0; j < 2; j++) begin : inner
      logic [7:0] cnt;
      always @(posedge clk) cnt <= 8'(cyc + i * 16 + j);
    end
  end
  for (genvar g = 0; g < 2; g++) begin : lana
    logic [7:0] cnt;
    assign cnt = iv + 8'(g);
  end
  assign o_alone = lanx[0].cnt;
  assign o_pair = lanx[0].cnt ^ lanx[1].cnt;
  assign o_right = r ^ lanx[0].cnt;
  assign via_assign = lana[1].cnt;
  always @(posedge clk) begin
    if (cyc > 0) begin
      `checkh(lane[0].cnt, 8'(cyc - 1) ^ (active() ? 8'h5a : 8'h0));
      `checkh(lane[1].cnt, 8'(cyc));
      `checkh(o_alone, 8'(cyc - 1) ^ (active() ? 8'h3c : 8'h0));
      `checkh(o_pair, 8'(cyc - 1) ^ (active() ? 8'h3c : 8'h0) ^ 8'(cyc));
      `checkh(o_right, r ^ 8'(cyc - 1) ^ (active() ? 8'h3c : 8'h0));
      `checkh(outer[0].inner[0].cnt, 8'(cyc - 1));
      `checkh(outer[0].inner[1].cnt, 8'(cyc) ^ (active() ? 8'h96 : 8'h0));
      `checkh(outer[1].inner[0].cnt, 8'(cyc + 15));
      `checkh(outer[1].inner[1].cnt, 8'(cyc + 16));
      `checkh(lana[0].cnt, iv);
      `checkh(lana[1].cnt, (iv + 8'd1) ^ (active() ? 8'ha5 : 8'h0));
      `checkh(via_assign, (iv + 8'd1) ^ (active() ? 8'ha5 : 8'h0));
    end
    r <= 8'h3c ^ 8'(cyc);
  end

  // Test: targets around conditional generate blocks: in an if-generate block (gi.g_en.cnt),
  // at module level next to block signals of the same name (gi.cnt), and under generate items
  // without begin/end (gi.genblk5.u.r, gi.genblk6.nb.w). Each target is read by its own
  // driver, so a fault also enters its next value.
  logic [7:0] gi_q, gi_p, gi_qs, gi_ps, gi_qu, gi_vw;
  logic [7:0] en_r = 8'h10, cs_r = 8'h10, ur_r = 8'h10, w_r = 8'h50;
  gen_if gi (
      .clk(clk),
      .q(gi_q),
      .p(gi_p),
      .qs(gi_qs),
      .ps(gi_ps),
      .qu(gi_qu),
      .vw(gi_vw)
  );
  always @(posedge clk) begin
    `checkh(gi_q, en_r ^ (active() ? 8'h69 : 8'h0));
    `checkh(gi_qs, cs_r ^ (active() ? 8'hc3 : 8'h0));
    `checkh(gi_p, 8'h40 + 8'(cyc));
    `checkh(gi_ps, 8'h40 + 8'(cyc));
    `checkh(gi_qu, ur_r ^ (active() ? 8'h0f : 8'h0));
    `checkh(gi_vw, w_r ^ (active() ? 8'hf0 : 8'h0));
    en_r <= (en_r ^ (active() ? 8'h69 : 8'h0)) + 8'd1;
    cs_r <= (cs_r ^ (active() ? 8'hc3 : 8'h0)) + 8'd1;
    ur_r <= (ur_r ^ (active() ? 8'h0f : 8'h0)) + 8'd1;
    w_r <= (w_r ^ (active() ? 8'hf0 : 8'h0)) + 8'd1;
  end

  // Test: targets inside generate loops: in a module instance (lcell[0].u.mid, lcell[1] not
  // bound), whole unpacked structs (lagg[1].gp bound, lagg[0].gp configured but not bound),
  // and interface signals of an instance and of an array element (lif[0].bi.data,
  // lif[1].barr[1].data)
  logic [7:0] qc[2];
  for (genvar g = 0; g < 2; g++) begin : lcell
    leaf_cell u (
        .i(iv + 8'(g * 16)),
        .o(qc[g])
    );
  end
  for (genvar k = 0; k < 2; k++) begin : lagg
    pair_t gp;
    always @(posedge clk) begin
      gp.x <= 8'h10 + 8'(k * 8) + 8'(cyc);
      gp.y <= 8'h50 + 8'(k * 8) + 8'(cyc);
    end
  end
  for (genvar m = 0; m < 2; m++) begin : lif
    simple_if bi ();
    simple_if barr[2] ();
    producer p (
        .b(bi),
        .val(iv + 8'(m))
    );
    producer pa0 (
        .b(barr[0]),
        .val(iv + 8'h20)
    );
    producer pa1 (
        .b(barr[1]),
        .val(iv + 8'h30)
    );
  end
  always @(posedge clk) begin
    if (cyc > 0) begin
      `checkh(qc[0], (iv + 8'd1) ^ (active() ? 8'h33 : 8'h0));
      `checkh(qc[1], iv + 8'd17);
      `checkh(lagg[0].gp.x, 8'h10 + 8'(cyc - 1));
      `checkh(lagg[0].gp.y, 8'h50 + 8'(cyc - 1));
      `checkh({lagg[1].gp.x, lagg[1].gp.y},
              {8'h18 + 8'(cyc - 1), 8'h58 + 8'(cyc - 1)} ^ (active() ? 16'hc33c : 16'h0));
      `checkh(lif[0].bi.data, iv ^ (active() ? 8'h55 : 8'h0));
      `checkh(lif[1].bi.data, iv + 8'd1);
      `checkh(lif[0].barr[1].data, iv + 8'h30);
      `checkh(lif[1].barr[1].data, (iv + 8'h30) ^ (active() ? 8'haa : 8'h0));
    end
  end

  // Test: targets in two instances of one module (s0.v, s1.v) and in instances of two sibling
  // modules (ia.va, ib.vb), each bound with its own id
  logic [7:0] ma = 8'd10;
  logic [7:0] q0, q1, qa, qb;
  sub_v s0 (
      .a(ma),
      .q(q0)
  );
  sub_v s1 (
      .a(ma),
      .q(q1)
  );
  sub_a ia (
      .a(ma),
      .q(qa)
  );
  sub_b ib (
      .a(ma),
      .q(qb)
  );
  always @(posedge clk) begin
    `checkh(q0, (ma + 8'd2) ^ (active() ? 8'h11 : 8'h0));
    `checkh(q1, (ma + 8'd2) ^ (active() ? 8'h22 : 8'h0));
    `checkh(qa, (ma + 8'd2) ^ (active() ? 8'h44 : 8'h0));
    `checkh(qb, (ma + 8'd3) ^ (active() ? 8'h88 : 8'h0));
    ma <= ma + 8'd9;
  end

  // Test: one instance name at two depths (u.u.sig, v.u.sig), and targets written in clocked
  // blocks next to a function local and an array (s.r, s.wb) that are configured but not
  // bound, so they keep their values and their callback is never called
  logic [7:0] ui = 8'h10, vi = 8'h20;
  logic [7:0] uo, vo;
  logic [7:0] sa = 8'd3;
  logic [7:0] sq, sq_r = 0;
  mid u (
      .i(ui),
      .o(uo)
  );
  other v (
      .i(vi),
      .o(vo)
  );
  sub_s s (
      .clk(clk),
      .a(sa),
      .q(sq)
  );
  always @(posedge clk) begin
    `checkh(uo, (ui + 8'd1) ^ (active() ? 8'h5a : 8'h0));
    `checkh(vo, (vi + 8'd1) ^ (active() ? 8'ha5 : 8'h0));
    if (cyc > 0) `checkh(sq, sq_r);
    ui <= ui + 8'd3;
    vi <= vi + 8'd5;
    sa <= sa + 8'd5;
    sq_r <= 8'(sa << 1) ^ sa;
  end
endmodule
