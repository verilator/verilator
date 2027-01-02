// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2012 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;

  typedef struct packed {bit m;} struct_t;
  struct_t s;

  initial begin
    s.nfmember = 0;  // Member not found
    s.missing.m = 1;
    $finish;
  end
endmodule
