// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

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
  int cyc = 0;
  always @(posedge clk) begin
    cyc <= cyc + 1;
    ->>s.e;
    if (cyc == 1) begin
      if (s == s2) $stop;
      s2 = s;
      if (s != s2) $stop;
      if (s.e != s2.e) $stop;
    end
    if (cyc == 3) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
