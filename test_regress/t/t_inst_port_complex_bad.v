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

interface bad_nansi_if;
  wire d;
  modport mp (input d);
endinterface

module unsup_nansi_iface_port (
  .p(bus)
);
  bad_nansi_if.mp bus;
endmodule

module mix2 (
  .a(x),
  input b,
  input c
);
  input x;
endmodule

module mix3 (
  input a,
  {b, c}
);
endmodule

module bad_param_type #(
  parameter type T = logic
) (
  .T(x)
);
  input x;
endmodule

module unsup_ref_sel (
  ref .p(arr[1])
);
  logic [3:0] arr [2];
endmodule

typedef struct packed {
  logic [3:0] f;
  logic [3:0] g;
} ref_s_t;

module unsup_ref_member (
  ref .p(s.f)
);
  ref_s_t s;
endmodule

module mix4 (
  .a(x),
  input .b(y)
);
  input x;
  logic y;
endmodule

module bad_dup_io_with_explicit (
  .p(a),
  a
);
  input a;
  input a;
endmodule

module bad_io_undef (
  inout .p(undef)
);
endmodule

module bad_ref_undef (
  ref .r(undef)
);
endmodule

module bad_param_empty #(
  parameter int P = 1
) (
  .P()
);
endmodule

module bad_bare_nonio_undef (
  .a(x),
  undef_bare,
  loc
);
  input x;
  logic loc;
endmodule

module bad_dup_bare_undef (
  u,
  u
);
endmodule

module bad_dup_bare_dup_io (
  a,
  a
);
  input a;
  input a;
endmodule

module bad_nansi_io_logic (
  .p(r)
);
  inout logic r;
endmodule

module bad_nansi_io_reg (
  .p(r)
);
  inout r;
  reg r;
endmodule
