// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

// A nonblocking event trigger of an event in a struct, which is not split into its members
typedef struct {
  event e;
  int x;
} s_t;

module t (
    input clk
);
  s_t s  /*verilator public_flat_rw*/;
  s_t s2;
  union {
    event e;
    int i;
  } u;
  int cyc = 0;
  always @(posedge clk) begin
    cyc <= cyc + 1;
    ->>s.e;
    if (cyc == 1) begin
      `checkd(s == s2, 0);
      s2 = s;
      `checkd(s == s2, 1);
      `checkd(s != s2, 0);
      `checkd(s.e == s2.e, 1);
    end
    if (cyc == 3) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
