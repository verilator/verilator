// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilator lint_off MULTITOP

module unsup_mixed_direction (
  .aio({ai, ao})
);
  input [3:0] ai;
  output [3:0] ao;
  assign ao = ~ai;
endmodule

module unsup_mixed_unnamed (
  {ai, ao}
);
  input ai;
  output ao;
  assign ao = ai;
endmodule

module unsup_mixed_rep (
  .p({2{ai, ao}})
);
  input ai;
  output ao;
  assign ao = 1'b0;
endmodule

module unsup_ansi_const_ref (
  const ref .crp(crvar)
);
  int crvar;
endmodule

module unsup_nansi_const_ref (
  .crp(crvar)
);
  const ref int crvar;
endmodule

module unsup_empty_const_ref (
  const ref .p()
);
endmodule
