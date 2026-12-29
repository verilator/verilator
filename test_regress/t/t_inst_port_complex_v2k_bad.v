// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilator lint_off MULTITOP

// Untyped non-ANSI wrapped ports default to nets (no CONTASSREG in V2K).
module v2k_cont (
  .p(o),
  .d(d)
);
  output o;
  input d;
  assign o = d;
endmodule

// Procedural write to an untyped non-ANSI wrapped port warns PROCASSWIRE.
module v2k_proc (
  .p(o),
  .d(d)
);
  output o;
  input d;
  always @* o = d;
endmodule

// Redeclared reg output stays a variable (no PROCASSWIRE).
module v2k_reg (
  .p(r),
  .d(d)
);
  output r;
  reg r;
  input d;
  always @* r = d;
endmodule
