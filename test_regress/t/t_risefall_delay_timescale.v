// DESCRIPTION: Verilator: Delays scaled by the module time unit and rounded to its precision
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: got=%0x exp=%0x (%s !== %s)\n", `__FILE__, `__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0)
`define check_all(exp) do begin `checkh(out_assign, exp); `checkh(out_buf, exp); `checkh(out_net, exp); end while(0)
// verilog_format: on

`timescale 1ns / 1ns

module coarse (
    output reg q,
    output reg r,
    output reg s,
    input in,
    output wire w
);
  real d = 0.4;
  assign #(0.4, 0.6) w = in;
  initial begin
    q = 0;
    #0.4 q = 1;
  end
  initial begin
    r = 0;
    #0.6 r = 1;
  end
  initial begin
    s = 0;
    #(d) s = 1;
  end
endmodule

interface coarse_ifc;
  bit q;
  initial begin
    q = 0;
    #0.4 q = 1;
  end
endinterface

`timescale 1ns / 1ps

module coarse_keyword (
    output reg q,
    output reg o
);
  timeunit 1ns;
  timeprecision 1ns;
  class Cls;
    task run(output reg o);
      o = 0;
      #0.4 o = 1;
    endtask
  endclass
  Cls c = new;
  initial begin
    q = 0;
    #0.4 q = 1;
  end
  initial c.run(o);
endmodule

module t;
  logic in = 1'b0;
  wire out_assign;
  wire out_buf;
  wire #(1.5, 2) out_net;

  assign #(1.5, 2) out_assign = in;
  buf #(1.5, 2) u_buf (out_buf, in);
  assign out_net = in;

  // A delay rounds to its own module's precision even when another module is finer
  logic coarse_q, coarse_r, coarse_s, coarse_in, coarse_w;
  coarse u_coarse (
      .q(coarse_q),
      .r(coarse_r),
      .s(coarse_s),
      .in(coarse_in),
      .w(coarse_w)
  );
  coarse_ifc u_ifc ();
  logic keyword_q, keyword_o;
  coarse_keyword u_keyword (
      .q(keyword_q),
      .o(keyword_o)
  );
  initial begin
    coarse_in = 1'b0;
    #0.1;
    `checkh(coarse_q, 1'b1);
    `checkh(coarse_s, 1'b1);
    `checkh(coarse_r, 1'b0);
    `checkh(keyword_q, 1'b1);
    `checkh(keyword_o, 1'b1);
    `checkh(u_ifc.q, 1'b1);
    coarse_in = 1'b1;
    #0.01;
    `checkh(coarse_w, 1'b1);
    #0.79;
    `checkh(coarse_r, 1'b0);
    #0.2;
    `checkh(coarse_r, 1'b1);
    coarse_in = 1'b0;
    #0.9;
    `checkh(coarse_w, 1'b1);
    #0.2;
    `checkh(coarse_w, 1'b0);
  end

  initial begin
    #10;
    `check_all(1'b0);
    in = 1'b1;
    #1.4;
    `check_all(1'b0);
    #0.2;
    `check_all(1'b1);
    in = 1'b0;
    #1.9;
    `check_all(1'b1);
    #0.2;
    `check_all(1'b0);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
