// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Targets by how they are driven, and leaves next to a clock leaf. While 20 <= $time < 50
// (the clock edges at 25, 35 and 45), every read of a bound target sees its value XOR the
// mask of its slot. Fault-free copies give the expected values.

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

package pkg;
  function automatic bit active();
    return $time >= 20 && $time < 50;
  endfunction
endpackage

module pass (
    input logic [7:0] i,
    output logic [7:0] o
);
  assign o = i;
endmodule

module sub_out (
    input logic clk,
    input logic rst,
    input logic [7:0] x,
    output logic [7:0] q_reg,
    output logic [7:0] q_self,
    output logic [7:0] q_arst,
    output logic [7:0] q_task,
    output logic [7:0] q_none,
    output logic [7:0] r_cond,
    output logic [7:0] r_task,
    output logic [7:0] r_pin
);
  task automatic tsk_w(input logic [7:0] a, output logic [7:0] r);
    r = a ^ 8'h0f;
  endtask
  task automatic tsk_r(input logic [7:0] a, output logic [7:0] r);
    r = a + 8'd3;
  endtask
  always @(posedge clk) q_reg <= x;
  always @(posedge clk)
    if (rst) q_self <= 8'h00;
    else q_self <= q_self + 8'd1;
  always @(posedge clk or posedge rst)
    if (rst) q_arst <= 8'h00;
    else q_arst <= q_arst ^ x;
  always_comb tsk_w(x, q_task);
  always_comb
    if (q_reg[0]) r_cond = 8'h11;
    else r_cond = 8'h22;
  always_comb tsk_r(q_reg, r_task);
  pass u_pin (
      .i(q_reg),
      .o(r_pin)
  );
endmodule

module sub_case (
    input logic [7:0] a,
    input logic [1:0] sel,
    output logic [7:0] o,
    output logic [7:0] o2
);
  always_comb begin
    case (sel)
      2'd0: o = a;
      2'd1: o = a << 1;
      2'd2: o = a + 8'd3;
      default: o = ~a;
    endcase
  end
  assign o2 = o ^ 8'haa;
endmodule

module leaf (
    input logic [7:0] x,
    output logic [7:0] y
);
  assign y = x ^ 8'h55;
endmodule

module mid (
    input logic [7:0] a,
    output logic [7:0] oa,
    output logic [7:0] ob
);
  assign oa = a + 8'd1;
  leaf l (
      .x(a),
      .y(ob)
  );
endmodule

module sub_bits (
    input logic [7:0] a,
    output logic [3:0] o
);
  for (genvar i = 0; i < 4; i++) begin : g
    assign o[i] = a[i] ^ a[i+4];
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

  // Test: output ports driven by a register (q_reg), by a register that reads the port back
  // (q_self, and q_arst with an asynchronous reset), by a task output argument (q_task), and
  // not driven at all (q_none)
  logic rst = 1;
  logic [7:0] x;
  logic [7:0] q_reg, q_self, q_arst, q_task, q_none, r_cond, r_task, r_pin;
  logic [7:0] reg_r = 0, self_r = 0, arst_r = 0;
  logic [7:0] reg_e;
  assign x = 8'h21 + 8'(cyc * 5);
  sub_out u (
      .clk(clk),
      .rst(rst),
      .x(x),
      .q_reg(q_reg),
      .q_self(q_self),
      .q_arst(q_arst),
      .q_task(q_task),
      .q_none(q_none),
      .r_cond(r_cond),
      .r_task(r_task),
      .r_pin(r_pin)
  );
  always @(posedge clk) begin
    reg_e = reg_r ^ (active() ? 8'h5a : 8'h0);
    if (cyc > 0) begin
      `checkh(q_reg, reg_e);
      `checkh(r_cond, reg_e[0] ? 8'h11 : 8'h22);
      `checkh(r_task, reg_e + 8'd3);
      `checkh(r_pin, reg_e);
      `checkh(q_self, self_r ^ (active() ? 8'h3c : 8'h0));
      `checkh(q_arst, arst_r ^ (active() ? 8'h96 : 8'h0));
      `checkh(q_task, (x ^ 8'h0f) ^ (active() ? 8'ha5 : 8'h0));
      `checkh(q_none, active() ? 8'h69 : 8'h0);
    end
    if (cyc == 1) rst <= 0;
    reg_r <= x;
    self_r <= rst ? 8'h00 : (self_r ^ (active() ? 8'h3c : 8'h0)) + 8'd1;
    arst_r <= rst ? 8'h00 : (arst_r ^ (active() ? 8'h96 : 8'h0)) ^ x;
  end

  // Test: outputs with several drivers: case branches of one block (s.o, also read inside its
  // module by o2), a continuous assignment (m.oa), and a submodule port (m.ob)
  logic [7:0] a = 8'h11;
  logic [1:0] sel = 0;
  logic [7:0] q, q2, qa, qb;
  logic [7:0] o_e;
  sub_case s (
      .a(a),
      .sel(sel),
      .o(q),
      .o2(q2)
  );
  mid m (
      .a(a),
      .oa(qa),
      .ob(qb)
  );
  always @(posedge clk) begin
    case (sel)
      2'd0: o_e = a;
      2'd1: o_e = a << 1;
      2'd2: o_e = a + 8'd3;
      default: o_e = ~a;
    endcase
    o_e = o_e ^ (active() ? 8'h33 : 8'h0);
    if (cyc > 0) begin
      `checkh(q, o_e);
      `checkh(q2, o_e ^ 8'haa);
      `checkh(qa, (a + 8'd1) ^ (active() ? 8'h0f : 8'h0));
      `checkh(qb, (a ^ 8'h55) ^ (active() ? 8'hf0 : 8'h0));
    end
    sel <= sel + 2'd1;
    a <= a + 8'd7;
  end

  // Test: a target driven bit by bit (sb.o)
  logic [7:0] ab = 8'ha5;
  logic [3:0] qbits;
  sub_bits sb (
      .a(ab),
      .o(qbits)
  );
  always @(posedge clk) begin
    if (cyc > 0) `checkh(qbits, (ab[3:0] ^ ab[7:4]) ^ (active() ? 4'hb : 4'h0));
    ab <= ab + 8'h13;
  end

  // Test: leaves next to a clock leaf of the same variable (clks[1] next to clks[0], p.b next
  // to p.c), and leaves two path steps deep (s2.in.x, s3.arr[1].x)
  typedef struct packed {
    logic c;
    logic [6:0] b;
  } pk_t;
  typedef struct {logic [7:0] x;} in_t;
  typedef struct {in_t in;} out_t;
  typedef struct {in_t arr[2];} arr_t;
  logic clks[2] = '{1'b0, 1'b0};
  pk_t p = '{c: 1'b0, b: 7'h00};
  out_t s2 = '{in: '{x: 8'h00}};
  arr_t s3 = '{arr: '{'{x: 8'h00}, '{x: 8'h00}}};
  logic clk1_r = 0;
  logic [6:0] pb_r = 0;
  logic [7:0] x2_r = 0, x3_r = 0;
  int pcnt = 0;
  always #5 clks[0] = ~clks[0];
  always #5 p.c = ~p.c;
  always @(posedge p.c) pcnt <= pcnt + 1;
  always @(posedge clks[0]) begin
    if (cyc > 0) begin
      `checkh(clks[1], clk1_r ^ active());
      `checkh(p.b, pb_r ^ (active() ? 7'h55 : 7'h0));
      `checkh(s2.in.x, x2_r ^ (active() ? 8'hc3 : 8'h0));
      `checkh(s3.arr[1].x, x3_r ^ (active() ? 8'h3c : 8'h0));
      `checkh(s3.arr[0].x, 8'h00);
      `checkh(pcnt, cyc);
    end
    clks[1] <= cyc[0];
    clk1_r <= cyc[0];
    p.b <= 7'h20 + 7'(cyc);
    pb_r <= 7'h20 + 7'(cyc);
    s2.in.x <= 8'h30 + 8'(cyc);
    x2_r <= 8'h30 + 8'(cyc);
    s3.arr[1].x <= 8'h40 + 8'(cyc);
    x3_r <= 8'h40 + 8'(cyc);
  end
endmodule
