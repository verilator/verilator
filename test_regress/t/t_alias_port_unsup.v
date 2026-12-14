// DESCRIPTION: Verilator: Verilog Test module for unsupported port/hier 'alias'
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module dir_alias (
    input wire [7:0] a,
    output wire [7:0] b
);
  // verilator lint_off ASSIGNIN
  alias a = b;
  // verilator lint_on ASSIGNIN
endmodule

module sub_hier;
  wire [3:0] a;
  wire [1:0] b;
  alias a[1:0] = b;
endmodule

module sub_up;
  assign t.up_b[0] = 1'b1;
endmodule

module t (
    inout wire [7:0] pa,
    inout wire [7:0] pb,
    input wire [7:0] x,
    output wire [7:0] y
);
  alias pa = pb;
  wire [7:0] y_rhs;
  wire [7:0] y_lhs;
  dir_alias u_dir (.a(x + 8'd1), .b(y));
  dir_alias u_dir_rhs (.a({x[7:4], x[3:0] + 4'd1}), .b(y_rhs));
  dir_alias u_dir_lhs (.a({x[7:4] + 4'd1, x[3:0]}), .b(y_lhs));
  sub_hier u_sub ();
  assign u_sub.b[1] = 1'b1;
  wire [3:0] up_a;
  wire [1:0] up_b;
  alias up_a[1:0] = up_b;
  sub_up u_up ();
endmodule
