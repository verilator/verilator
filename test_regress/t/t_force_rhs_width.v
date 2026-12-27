// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module sub (
    input logic clk,
    output logic q,
    output logic r
);
  logic s;
  always_ff @(posedge clk) s <= ~s;
  assign q = s;
  assign r = ~s;
endmodule

module t;
  logic clk = 0;
  logic q, r;
  sub u (.clk, .q, .r);

  always #5 clk = ~clk;

  // Reproducer from #9693: three 1-bit forces onto submodule signals.
  initial begin
    force u.s = 1'b1;
    force u.q = 1'b0;
    force u.r = 1'b1;
    #20;
    `checkh(u.s, 1'b1);
    `checkh(q, 1'b0);
    `checkh(r, 1'b1);
    release u.q;
    #20;
    `checkh(q, 1'b1);
    `checkh(r, 1'b1);
    release u.s;
    release u.r;
  end

  // Force and release signals of various widths, including partial releases.
  logic [1:0] rhs2 = 2'b10;
  logic [6:0] drv7 = 7'h15;
  logic [6:0] rhs7 = 7'h5a;
  logic [6:0] sig7;
  assign sig7 = drv7;

  logic [14:0] drv15 = 15'h1234;
  logic [14:0] rhs15 = 15'h5a3c;
  logic [14:0] sig15;
  assign sig15 = drv15;

  logic [30:0] drv31 = 31'h12345678;
  logic [30:0] rhs31 = 31'h2bcdef01;
  logic [30:0] sig31;
  assign sig31 = drv31;

  logic [62:0] drv63 = 63'h12345678_9abcdef0;
  logic [62:0] rhs63 = 63'h55aa33cc_0f1e2d3c;
  logic [62:0] sig63;
  assign sig63 = drv63;

  logic [94:0] drv95 = 95'h12345678_9abcdef0_13579bdf;
  logic [94:0] rhs95 = 95'h5a5a5a5a_0f0f0f0f_33cc55aa;
  logic [94:0] sig95;
  assign sig95 = drv95;

  logic [6:0] mem7[0:1];
  logic [2:0] mem_rhs3 = 3'b101;

  initial begin
    mem7[0] = 7'h2a;
    mem7[1] = 7'h55;
    #5;
    force sig7 = rhs7;
    force sig15 = rhs15;
    force sig31 = rhs31;
    force sig63 = rhs63;
    force sig95 = rhs95;
    force mem7[0][4:2] = mem_rhs3;
    #1;
    `checkh(sig7, 7'h5a);
    `checkh(sig15, 15'h5a3c);
    `checkh(sig31, 31'h2bcdef01);
    `checkh(sig63, 63'h55aa33cc_0f1e2d3c);
    `checkh(sig95, 95'h5a5a5a5a_0f0f0f0f_33cc55aa);
    `checkh(mem7[0], 7'h36);

    // Update runtime RHS values while forced.
    rhs7 = 7'h33;
    rhs15 = 15'h2b4d;
    rhs31 = 31'h13579bdf;
    rhs63 = 63'h2468ace0_13579bdf;
    rhs95 = 95'h11223344_55667788_99aabbcc;
    mem_rhs3 = 3'b011;
    #1;
    `checkh(sig7, 7'h33);
    `checkh(sig15, 15'h2b4d);
    `checkh(sig31, 31'h13579bdf);
    `checkh(sig63, 63'h2468ace0_13579bdf);
    `checkh(sig95, 95'h11223344_55667788_99aabbcc);
    `checkh(mem7[0], 7'h2e);

    // Released upper bits follow the driver; forced lower bits keep the RHS.
    release sig15[14:8];
    release sig31[30:16];
    release sig63[62:32];
    release sig95[94:64];
    release mem7[0][4:3];
    #1;
    `checkh(sig15, {drv15[14:8], rhs15[7:0]});
    `checkh(sig31, {drv31[30:16], rhs31[15:0]});
    `checkh(sig63, {drv63[62:32], rhs63[31:0]});
    `checkh(sig95, {drv95[94:64], rhs95[63:0]});
    `checkh(mem7[0][2], mem_rhs3[0]);

    // Released middle bits follow the driver; surrounding bits keep the RHS.
    release sig63[23:16];
    #1;
    `checkh(sig63, {drv63[62:32], rhs63[31:24], drv63[23:16], rhs63[15:0]});

    force sig63[40:39] = rhs2;
    force sig95[70:64] = rhs7;
    #1;
    `checkh(sig63, {drv63[62:41], rhs2, drv63[38:32], rhs63[31:24], drv63[23:16], rhs63[15:0]});
    `checkh(sig95, {drv95[94:71], rhs7, rhs95[63:0]});
    release sig63[40:39];
    release sig95[70:64];
    #1;
    `checkh(sig63, {drv63[62:32], rhs63[31:24], drv63[23:16], rhs63[15:0]});
    `checkh(sig95, {drv95[94:64], rhs95[63:0]});

    release sig7;
    release sig15;
    release sig31;
    release sig63;
    release sig95;
    release mem7[0];
    #40;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
