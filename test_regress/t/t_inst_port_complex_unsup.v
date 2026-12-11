// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilator lint_off MULTITOP

// Unsupported default values on inout/ref ports
module unsup_inout (
  inout .a(w) = 1'b0
);
  wire w;
endmodule

module unsup_ref (
  ref .r(v) = 1'b0
);
  logic v;
endmodule
