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
  // Elements and a member forced, the struct released at one site, which keeps their values
  // without a function
  typedef struct {
    logic [7:0] a[4];
    logic [7:0] b;
  } s_t;
  s_t s;
  int i;
  initial begin
    for (i = 0; i < 4; ++i) s.a[i] = 8'(i);
    s.b = 8'h0b;
    force s.a[1] = 8'h71;
    force s.a[2] = 8'h72;
    force s.b = 8'h7b;
    for (i = 0; i < 2; ++i) begin
      #1;
      `checkh(s.a[1], 8'h71);
      `checkh(s.a[2], 8'h72);
      `checkh(s.b, 8'h7b);
      release s;
      s.a[1] = 8'h21;
      #1;
      `checkh(s.a[1], 8'h21);
      `checkh(s.a[2], 8'h72);
      `checkh(s.b, 8'h7b);
      force s.a[1] = 8'h71;
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
