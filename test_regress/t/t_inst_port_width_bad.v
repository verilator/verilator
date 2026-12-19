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
  input .p({2{a}})
);
  logic a;
endmodule

module bad_mix_lval (
  inout .aio({w1 + 1'b1, w2})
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

module unsup_same_input (
  .p1(aa),
  .p2(aa),
  .y(y)
);
  input [3:0] aa;
  output [3:0] y;
  assign y = aa;
endmodule

module unsup_overlap_input (
  .p1(bb[5:0]),
  .p2(bb[7:2]),
  .y(y)
);
  input [7:0] bb;
  output [7:0] y;
  assign y = bb;
endmodule

module bad_in_param (
  input .p(P)
);
  localparam logic P = 1'b0;
endmodule

module unsup_overlap_arr (
  .p1(arr[0]),
  .p2(arr[0]),
  .y(y)
);
  input [3:0] arr [0:1];
  output [3:0] y;
  assign y = arr[0];
endmodule

module bad_mix_dyn (
  .aio({ai[idx], ao}),
  idx
);
  input [3:0] ai;
  input [1:0] idx;
  output ao;
  assign ao = 1'b0;
endmodule
