// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2004 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop fail=1
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t;

  bit fail;

  reg [7:0] a8;
  reg [6:0] a7;
  reg signed [7:0] s8;
  reg signed [63:0] qs64;
  reg [63:0] q64;
  reg [32:0] q33;

  // IEEE says for ** the size is L(i).  Thus Icarus Verilog is wrong in sizing some of the below.

  initial begin
    // verilog_format: off
    `checkh( (64'b1111 ** 64'b1110),  64'h67b6cfc1b29a21);
`ifndef NC
    `checkh( (-4'd1 ** -4'sd2),       4'h0);  //bug730
`endif
`ifndef VCS
    `checkh( (-4'd1 ** -4'd2),                4'h1);
    `checkh( (4'd15 ** 4'd14),                4'h1);
`endif
    `checkh( (64'h8765432187654321 ** 4'h1), 64'h8765432187654321);

    `checkh((-8'sh3 **  8'h3) ,  8'he5 );  // a**b  (-27)
    `checkh((-8'sh1 **  8'h2) ,  8'h1  );  // -1^odd=-1, -1^even=1
    `checkh((-8'sh1 **  8'h3) ,  8'hff );  // -1^odd=-1, -1^even=1
    `checkh(( 8'h0  **  8'h3) ,  8'h0  );  // 0
    `checkh(( 8'h1  **  8'h3) ,  8'h1  );  // 1
    `checkh(( 8'h3  **  8'h3) ,  8'h1b );  // a**b (27)
    `checkh(( 8'sh3 **  8'h3) ,  8'h1b );  // a**b (27)
    `checkh(( 8'h6  **  8'h3) ,  8'hd8 );  // a**b (216)
    `checkh(( 8'sh6 **  8'h3) ,  8'hd8 );  // a**b (216)

    `checkh((-8'sh3 **  8'sh3),  8'he5 );  // a**b
    `checkh((-8'sh1 **  8'sh2),  8'h1  );  // -1^odd=-1, -1^even=1
    `checkh((-8'sh1 **  8'sh3),  8'hff );  // -1^odd=-1, -1^even=1
    `checkh(( 8'h0  **  8'sh3),  8'h0  );  // 0
    `checkh(( 8'h1  **  8'sh3),  8'h1  );  // 1
    `checkh(( 8'h3  **  8'sh3),  8'h1b );  // a**b (27)
    `checkh(( 8'sh3 **  8'sh3),  8'h1b );  // a**b (27)
    `checkh(( 8'h6  **  8'sh3),  8'hd8 );  // a**b (216)
    `checkh(( 8'sh6 **  8'sh3),  8'hd8 );  // a**b (216)

    `checkh((-8'sh3 ** -8'sh0),  8'h1 );  // a**0 always 1
    `checkh((-8'sh1 ** -8'sh0),  8'h1 );  // a**0 always 1
    `checkh((-8'sh1 ** -8'sh0),  8'h1 );  // a**0 always 1
    `checkh(( 8'h0  ** -8'sh0),  8'h1 );  // a**0 always 1
    `checkh(( 8'h1  ** -8'sh0),  8'h1 );  // a**0 always 1
    `checkh(( 8'h3  ** -8'sh0),  8'h1 );  // a**0 always 1
    `checkh(( 8'sh3 ** -8'sh0),  8'h1 );  // a**0 always 1

    `checkh((-8'sh3 ** -8'sh0),  8'h1 );  // a**0 always 1
    `checkh((-8'sh1 ** -8'sh0),  8'h1 );  // a**0 always 1
    `checkh((-8'sh1 ** -8'sh0),  8'h1 );  // a**0 always 1
    `checkh(( 8'h0  ** -8'sh0),  8'h1 );  // a**0 always 1
    `checkh(( 8'h1  ** -8'sh0),  8'h1 );  // a**0 always 1
    `checkh(( 8'h3  ** -8'sh0),  8'h1 );  // a**0 always 1
    `checkh(( 8'sh3 ** -8'sh0),  8'h1 );  // a**0 always 1

`ifndef NC
    `checkh((-8'sh3 ** -8'sh3),  8'h0 );  // 0 (a<-1)
`endif
`ifndef IVERILOG
    `checkh((-8'sh1 ** -8'sh2),  8'sh1 );  // -1^odd=-1, -1^even=1
    `checkh((-8'sh1 ** -8'sh3), -8'sh1 );  // -1^odd=-1, -1^even=1
`endif
//    `checkh(( 8'h0  ** -8'sh3),  8'hx );  // x
    `checkh(( 8'h1  ** -8'sh3),  8'h1 );  // 1**b always 1
`ifndef NC
    `checkh(( 8'h3  ** -8'sh3),  8'h0 );  // 0
    `checkh(( 8'sh3 ** -8'sh3),  8'h0 );  // 0
`endif
    // verilog_format: on

    // The left operand is context determined, so the result width of an assignment applies to
    // it, including nested powers, and ** is right associative
    a8 = 8'd4;
    a7 = 7'd5;
    // verilator lint_off WIDTHEXPAND
    q64 = a8 ** 4 ** 1;
    `checkh(q64, 64'h100);
    q64 = a8 ** (4 ** 1);
    `checkh(q64, 64'h100);
    q64 = (a8 ** 4) ** 1;
    `checkh(q64, 64'h100);
    q64 = a8 ** 2 ** 2 ** 1;
    `checkh(q64, 64'h100);
    q33 = a7 ** 3 ** 1;
    `checkh(q33, 33'd125);
    s8 = -8'sd2;
    qs64 = s8 ** 3 ** 1;
    `checkh(qs64, -64'sd8);

    // The left operand takes its sign from the context, so a signed base is zero extended in an
    // unsigned expression and sign extended in a signed expression or a plain assignment, while
    // an unsigned base is always zero extended
    begin
      logic signed [3:0] sb4;
      logic [3:0] ub4;
      logic signed [9:3] sb7;
      logic [1:0] pw;
      logic signed [1:0] spw;
      logic [15:0] u16;
      logic [14:0] u15;
      logic signed [15:0] s16;
      int u;
      pw = 2'd3;
      spw = 2'sd1;
      for (int i = -8; i < 8; ++i) begin
        u = i & 15;
        sb4 = 4'(i);
        u16 = (sb4 ** pw) + 16'd0;
        `checkh(u16, 16'(u * u * u));
        u16 = (sb4 ** spw) + 16'd0;
        `checkh(u16, 16'(u));
        s16 = (sb4 ** pw) + 16'sd0;
        `checkh(s16, 16'(i * i * i));
        u16 = sb4 ** pw;
        `checkh(u16, 16'(i * i * i));
        ub4 = 4'(i);
        s16 = ub4 ** pw;
        `checkh(s16, 16'(u * u * u));
        s16 = (ub4 ** pw) + 16'sd0;
        `checkh(s16, 16'(u * u * u));
      end
      for (int i = -64; i < 64; i += 7) begin
        u = i & 127;
        sb7 = 7'(i);
        u15 = (sb7 ** pw) + 15'd0;
        `checkh(u15, 15'(u * u * u));
      end
    end

    begin
      logic signed [32:0] sb33;
      logic [32:0] ub33;
      logic [1:0] pw;
      logic [64:0] u65;
      pw = 2'd3;
      for (int i = 0; i < 8; ++i) begin
        sb33 = -33'sd1 - 33'(i);
        ub33 = sb33;
        u65 = (sb33 ** pw) + 65'd0;
        `checkh(u65, 65'(ub33) * 65'(ub33) * 65'(ub33));
      end
    end

    // A negative exponent depends on the sign of the context: 65535 ** -1 is 0 in an unsigned
    // expression, but -1 ** -1 is -1 in a signed expression
    begin
      logic signed [15:0] sb16;
      logic signed [2:0] npw;
      logic [15:0] u16;
      logic signed [15:0] s16;
      sb16 = -16'sd1;
`ifndef IVERILOG
`ifndef NC
      for (int k = 1; k < 4; ++k) begin
        npw = 3'(-k);
        u16 = (sb16 ** npw) + 16'd0;
        `checkh(u16, 16'h0);
        s16 = (sb16 ** npw) + 16'sd0;
        `checkh(s16, k[0] ? 16'hffff : 16'h1);
      end
`endif
`endif
    end
    // verilator lint_on WIDTHEXPAND

    if (fail) $stop;
    else $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
