// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);
  int cyc = 0;
  reg [63:0] crc = 64'h5aef0c8d_d70a4497;

  wire [31:0] a = crc[31:0];
  wire [31:0] b;
  sub s (.a(a), .b(b));

  // Non-inout child port alias (rewritten output pin disconnected in parent)
  wire [14:0] d_in = crc[14:0];
  wire [14:0] d_out;
  dir_bswap u_dir (.a(d_in), .b(d_out));

  // Bare multi-net alias chained onto a child port alias
  wire [6:0] ch_a = crc[22:16];
  wire [6:0] ch_b, ch_c, ch_d;
  pass_io u_pass (.p(ch_a), .q(ch_b));
  alias ch_b = ch_c = ch_d;

  // One-sided, empty, partially merged, wider-canonical, input, and same-net bindings
  wire [7:0] one_in = crc[31:24];
  wire [7:0] one_omit_out, one_empty_obs;
  wire [7:0] part_in = crc[39:32];
  wire [3:0] part_obs_hi, part_obs_lo;
  wire [7:0] part_drv_out, in_only_obs;
  wire [3:0] wide_in = crc[43:40];
  wire [3:0] wide_obs;
  wire [7:0] wide_user;
  assign wide_user[7:4] = crc[47:44];
  wire [3:0] wide_user_obs;
  wire [6:0] same_w = crc[50:44];
  // verilator lint_off PINMISSING
  // verilator lint_off PINCONNECTEMPTY
  io_one_drv u_omit_drv (.val(one_in), .b(one_omit_out));
  io_one_obs u_empty_obs (.a(), .b(one_in), .obs(one_empty_obs));
  part_io_obs u_part_obs (.b(part_in), .obs_hi(part_obs_hi), .obs_lo(part_obs_lo));
  part_io_drv u_part_drv (.val(part_in), .b(part_drv_out));
  in_one_obs u_in_one (.b(part_in), .obs(in_only_obs));
  wide_canon_io u_wide_one (.b(wide_in), .obs(wide_obs));
  pass_io u_only_p (.p(ch_a));
  // verilator lint_on PINCONNECTEMPTY
  // verilator lint_on PINMISSING
  pass_io u_same (.p(same_w), .q(same_w));
  wide_canon_io u_wide_user (.a(wide_user), .b(wide_in), .obs(wide_user_obs));

  // Literals outside the aliased slice of a connected child port expression
  wire [7:0] pin_slice_w = crc[58:51];
  wire [3:0] pin_lo_out;
  wire [3:0] pin_hi_out;
  part_in_lo_alias u_pin_lo (.a({4'b1010, pin_slice_w[3:0]}), .b(pin_lo_out));
  part_in_hi_alias u_pin_hi (.a({pin_slice_w[7:4], 4'b0101}), .b(pin_hi_out));

  // Matching non-wire net types (tri1 + tri1, wire + tri) across child port aliases
  tri1 [3:0] t1_a;
  tri1 [3:0] t1_b;
  assign t1_a = crc[62] ? crc[62:59] : 4'bz;
  tri1_alias u_tri1 (.a(t1_a), .b(t1_b));

  wire [6:0] wt_a = crc[6:0];
  tri [6:0] wt_b;
  pass_io u_wt (.p(wt_a), .q(wt_b));

  // Arrayed instances with aliased ports (packed per-instance, broadcast, and directional)
  wire [20:0] arr_in = crc[20:0];
  wire [20:0] arr_out;
  pass_io u_arr[2:0] (.p(arr_in), .q(arr_out));
  wire [6:0] arr_bc_in = crc[27:21];
  wire [20:0] arr_bc_out;
  pass_io u_arr_bc[2:0] (.p(arr_bc_in), .q(arr_bc_out));
  wire [29:0] arr_d_in = crc[29:0];
  wire [29:0] arr_d_out;
  dir_bswap u_dir_arr[1:0] (.a(arr_d_in), .b(arr_d_out));

  // IO port aliased to internal wires declared before and after the port
  wire [3:0] io_int_p;
  assign io_int_p[3:2] = crc[35:34];
  wire [3:0] io_int_q;
  io_int_alias u_io_int (.drv(crc[33:32]), .p(io_int_p), .q(io_int_q));

  // Self-aliased slices on the same IO port
  wire [7:0] self_port_w;
  assign self_port_w[3:0] = crc[39:36];
  self_port_alias u_self_port (.a(self_port_w));

  always @(posedge clk) begin
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    `checkh(a, crc[31:0]);
    `checkh(b, crc[31:0]);
    `checkh(d_out, {crc[6:0], crc[14:7]});
    `checkh(ch_b, crc[22:16]);
    `checkh(ch_c, crc[22:16]);
    `checkh(ch_d, crc[22:16]);
    `checkh(one_omit_out, crc[31:24]);
    `checkh(one_empty_obs, crc[31:24]);
    `checkh(part_obs_hi, crc[39:36]);
    `checkh(part_obs_lo, crc[35:32]);
    `checkh(part_drv_out, crc[39:32]);
    `checkh(in_only_obs, crc[39:32]);
    `checkh(wide_obs, crc[43:40]);
    `checkh(wide_user_obs, crc[43:40]);
    `checkh(wide_user, {crc[47:44], crc[43:40]});
    `checkh(pin_lo_out, crc[54:51]);
    `checkh(pin_hi_out, crc[58:55]);
    `checkh(t1_b, crc[62] ? crc[62:59] : 4'hf);
    `checkh(wt_b, crc[6:0]);
    `checkh(arr_out, crc[20:0]);
    `checkh(arr_bc_out, {3{crc[27:21]}});
    `checkh(arr_d_out, {crc[21:15], crc[29:22], crc[6:0], crc[14:7]});
    `checkh(io_int_q, crc[35:32]);
    `checkh(io_int_p[1:0], crc[33:32]);
    `checkh(self_port_w[7:4], crc[39:36]);
    if (cyc == 16) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule

module sub (
    inout wire [31:0] a,
    inout wire [31:0] b
);
  alias a = b;
endmodule

module dir_bswap (
    input wire [14:0] a,
    output wire [14:0] b
);
  // verilator lint_off ASSIGNIN
  alias {a[6:0], a[14:7]} = b;
  // verilator lint_on ASSIGNIN
endmodule

module pass_io (
    inout wire [6:0] p,
    inout wire [6:0] q
);
  alias p = q;
endmodule

module io_one_drv (
    input wire [7:0] val,
    inout wire [7:0] a,
    inout wire [7:0] b
);
  alias a = b;
  assign b = val;
endmodule

module io_one_obs (
    inout wire [7:0] a,
    inout wire [7:0] b,
    output wire [7:0] obs
);
  alias a = b;
  assign obs = b;
endmodule

module part_io_obs (
    inout wire [3:0] a,
    inout wire [7:0] b,
    output wire [3:0] obs_hi,
    output wire [3:0] obs_lo
);
  alias a = b[3:0];
  assign obs_hi = b[7:4];
  assign obs_lo = b[3:0];
endmodule

module part_io_drv (
    input wire [7:0] val,
    inout wire [3:0] a,
    inout wire [7:0] b
);
  alias a = b[3:0];
  assign b = val;
endmodule

module in_one_obs (
    input wire [7:0] a,
    input wire [7:0] b,
    output wire [7:0] obs
);
  // verilator lint_off ASSIGNIN
  alias a = b;
  // verilator lint_on ASSIGNIN
  assign obs = b;
endmodule

module wide_canon_io (
    inout wire [7:0] a,
    inout wire [3:0] b,
    output wire [3:0] obs
);
  alias a[3:0] = b;
  assign obs = b;
endmodule

module part_in_lo_alias (
    input wire [7:0] a,
    output wire [3:0] b
);
  // verilator lint_off ASSIGNIN
  alias a[3:0] = b;
  // verilator lint_on ASSIGNIN
endmodule

module part_in_hi_alias (
    input wire [7:0] a,
    output wire [3:0] b
);
  // verilator lint_off ASSIGNIN
  alias a[7:4] = b;
  // verilator lint_on ASSIGNIN
endmodule

module tri1_alias (
    inout tri1 [3:0] a,
    inout tri1 [3:0] b
);
  alias a = b;
endmodule

module io_int_alias (drv, p, q);
  input wire [1:0] drv;
  wire [3:0] w;
  inout wire [3:0] p;
  output wire [3:0] q;
  wire [3:0] w_after;
  alias w = p;
  alias p = w_after;
  assign w[1:0] = drv;
  assign q = {w_after[3:2], w[1:0]};
endmodule

module self_port_alias (
    inout wire [7:0] a
);
  alias a[7:4] = a[3:0];
endmodule
