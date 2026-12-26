// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain, for
// any use, without warranty, 2026 by Antmicro.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)

`define IMPURE_ONE |($random | $random)
// verilog_format: on

module t;
  reg [1:0] a = 2;
  bit [1:0] b = 1;
  bit [1:0] c = 0;

  initial begin
    force a = b;
    if (`IMPURE_ONE == 1) force a = c;
    if (`IMPURE_ONE == 0) force a = b;
    c = 3;
    b = 2;
    #1;
    `checkh(a, 3);
    if (`IMPURE_ONE == 1) force a = b;
    if (`IMPURE_ONE == 0) force a = c;
    c = 2;
    b = 1;
    #1;
    `checkh(a, 1);
    #1 $finish;
  end

  // The driver chosen by if/else stays after the condition changes
  wire [6:0] w = 7'h0;
  reg [6:0] r;
  bit sel;
  initial begin
    sel = `IMPURE_ONE;
    if (sel) force w = 7'h11;
    else force w = 7'h22;
    // verilator lint_off IEEEMAYDEPRECATE
    if (sel) assign r = 7'h33;
    else assign r = 7'h44;
    // verilator lint_on IEEEMAYDEPRECATE
    #1 sel = 0;
    #1;
    `checkh(w, 7'h11);
    `checkh(r, 7'h33);
  end

  // A procedural assign follows its RHS and overrides later procedural assignments
  reg [6:0] x;
  reg [6:0] rx;
  initial begin
    x = 7'h55;
    // verilator lint_off IEEEMAYDEPRECATE
    assign rx = x;
    // verilator lint_on IEEEMAYDEPRECATE
    x = 7'h66;
    rx = 7'h77;
    #1;
    `checkh(rx, 7'h66);
  end

endmodule
