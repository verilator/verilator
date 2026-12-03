// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  logic [15:0] a = 16'hffff;
  logic [15:0] b = 16'hffff;
  logic [15:0] c = 16'hffff;
  logic [15:0] d = 16'hffff;
  logic [23:0] e = 24'hffffff;
  logic [15:0] f = 16'hffff;
  logic [15:0] g = 16'hffff;
  event ev;
  int f_done = 0;
  int g_done = 0;

  // Nonblocking, assigned at time 10
  initial begin
    #10;
    // First delayed
    a[15:8] <= #20 8'h12;
    a[7:0] <= 8'h34;
    // Second delayed
    b[15:8] <= 8'h12;
    b[7:0] <= #20 8'h34;
    // Different delays, lower bits first
    c[7:0] <= #20 8'h34;
    c[15:8] <= #40 8'h12;
    // Same delay
    d[15:8] <= #20 8'h12;
    d[7:0] <= #20 8'h34;
    // Only last of three delayed
    e[23:16] <= 8'h12;
    e[15:8] <= 8'h34;
    e[7:0] <= #20 8'h56;
  end

  // Blocking, each delay is waited for in turn
  initial begin
    f[15:8] = #20 8'h12;
    f[7:0] = #20 8'h34;
    f_done = int'($time);
  end

  // Blocking, each event is waited for in turn
  initial begin
    g[15:8] = @(ev) 8'h12;
    g[7:0] = @(ev) 8'h34;
    g_done = int'($time);
  end
  initial begin
    #30 ->ev;
    #20 ->ev;
  end

  initial begin
    #15;  // time 15
    `checkh(a, 16'hff34);
    `checkh(b, 16'h12ff);
    `checkh(c, 16'hffff);
    `checkh(d, 16'hffff);
    `checkh(e, 24'h1234ff);
    `checkh(f, 16'hffff);
    `checkh(g, 16'hffff);
    #20;  // time 35
    `checkh(a, 16'h1234);
    `checkh(b, 16'h1234);
    `checkh(c, 16'hff34);
    `checkh(d, 16'h1234);
    `checkh(e, 24'h123456);
    `checkh(f, 16'h12ff);
    `checkh(g, 16'h12ff);
    `checkd(f_done, 0);
    `checkd(g_done, 0);
    #20;  // time 55
    `checkh(c, 16'h1234);
    `checkh(f, 16'h1234);
    `checkh(g, 16'h1234);
    `checkd(f_done, 40);
    `checkd(g_done, 50);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
