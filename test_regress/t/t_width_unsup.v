// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  typedef struct {int a;} u_t;
  u_t u;
  int ab[string];
  int q[$];
  int w, a, r;

  initial begin
    ab = {2{ab}};
    q.bogus();
    r = w'(a);
    u = 40'(u);
  end
endmodule
