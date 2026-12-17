// DESCRIPTION: Verilator: Verilog Test module for redundant slice/port 'alias'
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module sub (
    inout wire [3:0] a,
    inout wire [3:0] b
);
  alias a = b;
  alias b = a;
endmodule

module t;
  wire [3:0] sa, sb;
  sub u_sub (.a(sa), .b(sb));

  wire [3:0] p;
  alias p[3:0] = p[3:0];

  wire [15:0] bus16;
  wire [11:0] low12, high12;
  alias bus16[11:0] = low12;
  alias bus16[15:4] = high12;
  alias bus16 = {high12[11:8], low12};

  wire [7:0] ov_a, ov_b;
  alias ov_a[7:4] = ov_b[7:4];
  alias ov_a[5:0] = ov_b[5:0];

  wire [7:0] self_sw;
  alias self_sw[7:4] = self_sw[3:0];
  alias self_sw[3:0] = self_sw[7:4];

  wand [3:0] nt_a;
  wor [3:0] nt_b;
  alias nt_a[1:0] = nt_b[1:0];

  wand [3:0] nt_c;
  wire [3:0] nt_d;
  alias nt_c = nt_d;
  alias {nt_a[1:0], nt_a[3:2]} = {nt_b[1:0], nt_b[3:2]};
endmodule
