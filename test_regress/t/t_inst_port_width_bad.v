// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilator lint_off MULTITOP

module bad_in_const (
  input .p(1'b0)
);
endmodule

module bad_in_expr (
  input .p(a + b)
);
  logic a;
  logic b;
endmodule

module bad_in_dyn (
  input .p(vec[idx])
);
  logic [7:0] vec;
  logic [2:0] idx;
endmodule

module bad_in_rep (
  input [1:0] .p({2{a}})
);
  logic a;
endmodule

module bad_mix_lval (
  inout [1:0] .aio({w1 + 1'b1, w2})
);
  wire w1 = 1'b0;
  wire w2;
endmodule

module bad_io_expr (
  inout .p(w1 + w2)
);
  wire w1;
  wire w2;
endmodule

module bad_io_dyn (
  inout .p(vec[idx])
);
  wire [7:0] vec;
  wire [2:0] idx;
endmodule

module bad_io_arr_dyn (
  inout .pa(arr[idx])
);
  wire arr [0:3];
  wire [1:0] idx;
endmodule

module unsup_io_arr (
  inout .p(arr[0])
);
  wire arr [0:1];
endmodule
