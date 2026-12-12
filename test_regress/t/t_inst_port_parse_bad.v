// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilator lint_off MULTITOP

module mix2 (
  .a(x),
  input b
);
  input x;
endmodule

module mix3 (
  input a,
  {b, c}
);
endmodule

module bad_ansi_ps (
  input a[3+:2]
);
endmodule

module bad_nansi_def (
  .a(x) = 1'b0
);
  input x;
endmodule

module bad_nansi_unsz (
  a[]
);
  input a;
endmodule
