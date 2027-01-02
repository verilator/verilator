// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Guillem Cabo
// SPDX-License-Identifier: CC0-1.0

// A tristate value reaching a tristate driver through a wire whose only driver is Z

module t (
    inout p,
    input c1,
    input c2,
    input i
);
  wire n;  // no driver but Z
  wire w;  // no Z of its own
  assign n = 1'bz;
  assign w = c2 ? i : n;
  assign p = c1 ? i : w;
endmodule
