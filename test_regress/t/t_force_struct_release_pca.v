// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 BRDR LIFE
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t;
  // A procedural continuous assignment reads a member above forced paths of a struct, which is
  // released at two sites.  Its right-hand side follows the values the release keeps at once.
  typedef struct packed {
    logic [3:0] x;
    logic [3:0] y;
  } p_t;
  typedef struct {
    p_t p;
    logic [7:0] b;
  } s_t;
  s_t s;
  logic [7:0] yp;
  initial begin
    s.p = 8'h12;
    s.b = 8'h02;
    // verilator lint_off IEEEMAYDEPRECATE
    assign yp = s.p;
    // verilator lint_on IEEEMAYDEPRECATE
    force s.p.x = 4'h5;
    force s.b = 8'h66;
    #1;
    release s;
    `checkh(yp, 8'h52);
    `checkh(s.p, 8'h52);
    `checkh(s.b, 8'h66);
    force s.p.x = 4'h7;
    #1;
    release s;
    `checkh(yp, 8'h72);
    s.b = 8'h11;
    s.p.y = 4'h3;
    #1;
    `checkh(s.b, 8'h11);
    `checkh(yp, 8'h73);
  end

  // The same with a forceable struct and elements forced
  typedef struct {
    logic [7:0] a[2];
    logic [7:0] b;
  } f_t;
  f_t f  /*verilator forceable*/;
  logic [7:0] fp;
  initial begin
    f.a[0] = 8'h10;
    f.a[1] = 8'h11;
    // verilator lint_off IEEEMAYDEPRECATE
    assign fp = f.a[1];
    // verilator lint_on IEEEMAYDEPRECATE
    force f.a[0] = 8'h70;
    force f.a[1] = 8'h71;
    #1;
    `checkh(fp, 8'h71);
    release f;
    `checkh(fp, 8'h71);
    `checkh(f.a[0], 8'h70);
    f.a[1] = 8'h21;
    #1;
    `checkh(fp, 8'h21);
    force f.a[1] = 8'h72;
    #1;
    `checkh(fp, 8'h72);
    release f;
    `checkh(fp, 8'h72);
    f.a[0] = 8'h30;
    #1;
    `checkh(f.a[0], 8'h30);
    `checkh(fp, 8'h72);
  end

  initial begin
    #10;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
