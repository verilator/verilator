// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilator lint_off MULTITOP

module bad_dup1 (
  .a(x),
  .a(x)
);
  input x;
endmodule

module bad_dup2 (
  a,
  .a(a)
);
  input a;
endmodule

module bad_dup3 (
  .a(x),
  a
);
  input x;
  input a;
endmodule

module bad_undef (
  .a(missing)
);
endmodule

module bad_nonio (
  .a(loc)
);
  logic loc;
endmodule

module bad_param #(
  parameter int P = 1
) (
  .P(x)
);
  input x;
endmodule

module bad_io_nonnet (
  inout .p(r)
);
  logic r;
endmodule

module bad_ref_net (
  ref .r(w)
);
  wire w;
endmodule

module bad_ref_expr (
  ref .r({x, y})
);
  logic x;
  logic y;
endmodule

module bad_mix_ref (
  .p({ai, r})
);
  input ai;
  ref r;
endmodule

module bad_mix_body (
  input a
);
  input b;
endmodule

module bad_nansi_const (
  .p(1'b0)
);
endmodule

module bad_nansi_mix_rep (
  .p({2{ai, ao}})
);
  input ai;
  output ao;
  assign ao = 1'b0;
endmodule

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

module bad_param_type #(
  parameter type T = logic
) (
  .T(x)
);
  input x;
endmodule
