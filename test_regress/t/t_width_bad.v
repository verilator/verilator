// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  class C;
  endclass
  C c;
  int i;
  int a[2];
  string s;

  task automatic mytask(input string fmt /*verilator sformat*/);
  endtask

  initial begin
    i = c[1:0];
    i = c[i+:2];
    a = '{0{1}};
    mytask(s);
  end
endmodule
