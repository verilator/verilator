// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Hyeonggyu Kim
// SPDX-License-Identifier: CC0-1.0

module t;
  logic x;

  task a();
    cc();
    b();
  endtask
  task b();
    a();
  endtask
  task cc();
    #1;
  endtask

  // 'a' suspends through 'cc'; 'b' is in a cycle with 'a' and must also be
  // reported even though 'a' is evaluated first
  always @* if (x) a();
  always @* if (x) b();
endmodule
