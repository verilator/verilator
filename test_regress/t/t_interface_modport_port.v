// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Surya Teja Bandlamudi
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0x exp=%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

interface bus_if #(
    parameter int W = 15
);
  logic [W-1:0] data;
  logic [W-1:0] resp;
  logic [W-1:0] tag;

  function automatic logic [W-1:0] xform(input logic [W-1:0] v);
    return v ^ W'('h55);
  endfunction

  task automatic set_tag(input logic [W-1:0] v);
    tag = v;
  endtask

  modport slave(input data, output resp, tag, import xform, set_tag);
  modport master(output data, input resp, tag);
endinterface

interface outer_if (
    bus_if sub_port
);
  bus_if sub ();
endinterface

module bus_drv #(
    parameter int W = 15
) (
    bus_if.slave p,
    input logic [W-1:0] mask
);
  assign p.resp = p.data ^ mask;
endmodule

module bus_mon #(
    parameter int W = 15
) (
    bus_if.master p,
    output logic [W-1:0] seen
);
  assign seen = p.resp;
endmodule

module sub #(
    parameter int W = 15
) (
    input logic clk,
    bus_if i,
    input logic [W-1:0] mask,
    output logic [W-1:0] fn_out,
    output logic [W-1:0] rd_seen[2]
);
  bus_drv #(
      .W(W)
  ) u_drv (
      .p(i.slave),
      .mask(mask)
  );
  bus_mon #(
      .W(W)
  ) u_mon[2] (
      .p(i.master),
      .seen(rd_seen)
  );
  assign fn_out = i.slave.xform(i.slave.resp) ^ W'(i.slave.W);
  always @(negedge clk) i.slave.set_tag(mask + W'(1));
endmodule

module sub_nansi (
    i,
    seen
);
  bus_if i;
  output logic [14:0] seen;
  bus_mon u_mon (
      .p(i.master),
      .seen(seen)
  );
endmodule

module sub_wrap #(
    parameter int W = 15
) (
    input logic clk,
    bus_if i,
    input logic [W-1:0] mask,
    output logic [W-1:0] fn_out,
    output logic [W-1:0] rd_seen[2]
);
  sub #(
      .W(W)
  ) u_sub (
      .clk(clk),
      .i(i),
      .mask(mask),
      .fn_out(fn_out),
      .rd_seen(rd_seen)
  );
endmodule

module sub_ports (
    bus_if i_arr[3:1],
    bus_if i_mat[1:0][2:4],
    outer_if oi,
    output logic [14:0] mat_resp
);
  bus_drv u_a1 (
      .p(i_arr[1].slave),
      .mask(15'h11)
  );
  for (genvar g = 2; g <= 3; ++g) begin : g_arr
    bus_drv u_ag (
        .p(i_arr[g].slave),
        .mask(15'h10 + 15'(g))
    );
  end
  bus_drv u_m02 (
      .p(i_mat[0][2].slave),
      .mask(15'h20)
  );
  bus_drv u_m14 (
      .p(i_mat[1][4].slave),
      .mask(15'h21)
  );
  assign mat_resp = i_mat[1][4].slave.resp;
  bus_drv u_sub (
      .p(oi.sub.slave),
      .mask(15'h30)
  );
  bus_drv u_subp (
      .p(oi.sub_port.slave),
      .mask(15'h31)
  );
endmodule

// Uninstantiated default K=0 specialization with local bus_if (#8126)
module cfg_unused #(
    parameter int K = 0
) (
    input logic [14:0] seed,
    output logic [14:0] resp
);
  bus_if aux ();
  assign aux.data = seed + 15'(K * 4);
  bus_drv u_aux (
      .p(aux.slave),
      .mask(15'h0f)
  );
  assign resp = aux.resp;
endmodule

module t (
    input clk
);
  int cyc = 0;
  bit [63:0] crc = 64'h5aef0c8d_d70a4497;

  bus_if u_if_a ();
  wire [14:0] mask_a = crc[29:15];
  assign u_if_a.data = crc[14:0];
  logic [14:0] a_fn;
  logic [14:0] a_rd[2];
  sub u_sub_a (
      .clk(clk),
      .i(u_if_a),
      .mask(mask_a),
      .fn_out(a_fn),
      .rd_seen(a_rd)
  );
  logic [14:0] nansi_seen;
  sub_nansi u_nansi (
      .i(u_if_a),
      .seen(nansi_seen)
  );
  logic [14:0] hier_seen;
  bus_mon u_hier_mon (
      .p(u_sub_a.i.master),
      .seen(hier_seen)
  );
  always @(posedge clk) begin
    if (cyc >= 2) begin
      automatic logic [14:0] exp_a = crc[14:0] ^ mask_a;
      `checkh(u_if_a.resp, exp_a);
      `checkh(a_fn, exp_a ^ 15'h55 ^ 15'd15);
      `checkh(u_if_a.tag, mask_a + 15'd1);
      `checkh(a_rd[0], exp_a);
      `checkh(a_rd[1], exp_a);
      `checkh(nansi_seen, exp_a);
      `checkh(hier_seen, exp_a);
    end
  end

  bus_if u_if_subs[1:3] ();
  assign u_if_subs[1].data = crc[44:30];
  assign u_if_subs[2].data = crc[59:45];
  assign u_if_subs[3].data = crc[31:17];
  logic [14:0] subs_fn[1:3];
  logic [14:0] subs_rd[1:3][2];
  sub u_subs[1:3] (
      .clk(clk),
      .i(u_if_subs),
      .mask(crc[14:0]),
      .fn_out(subs_fn),
      .rd_seen(subs_rd)
  );
  logic [14:0] hier_arr_seen;
  bus_mon u_hier_arr_mon (
      .p(u_subs[2].i.master),
      .seen(hier_arr_seen)
  );
  always @(posedge clk) begin
    if (cyc >= 2) begin
      `checkh(subs_fn[1], (crc[44:30] ^ crc[14:0]) ^ 15'h55 ^ 15'd15);
      `checkh(subs_fn[2], (crc[59:45] ^ crc[14:0]) ^ 15'h55 ^ 15'd15);
      `checkh(subs_fn[3], (crc[31:17] ^ crc[14:0]) ^ 15'h55 ^ 15'd15);
      `checkh(subs_rd[1][0], crc[44:30] ^ crc[14:0]);
      `checkh(subs_rd[2][1], crc[59:45] ^ crc[14:0]);
      `checkh(subs_rd[3][0], crc[31:17] ^ crc[14:0]);
      `checkh(subs_rd[1][1] ^ subs_rd[2][0] ^ subs_rd[3][1],
              crc[44:30] ^ crc[59:45] ^ crc[31:17] ^ crc[14:0]);
      `checkh(hier_arr_seen, crc[59:45] ^ crc[14:0]);
    end
  end

  bus_if #(.W(19)) u_if_b ();
  wire [18:0] mask_b = crc[37:19];
  assign u_if_b.data = crc[18:0];
  logic [18:0] b_fn;
  logic [18:0] b_rd[2];
  sub_wrap #(
      .W(19)
  ) u_wrap_b (
      .clk(clk),
      .i(u_if_b),
      .mask(mask_b),
      .fn_out(b_fn),
      .rd_seen(b_rd)
  );
  always @(posedge clk) begin
    if (cyc >= 2) begin
      automatic logic [18:0] exp_b = crc[18:0] ^ mask_b;
      `checkh(u_if_b.resp, exp_b);
      `checkh(b_fn, exp_b ^ 19'h55 ^ 19'd19);
      `checkh(u_if_b.tag, mask_b + 19'd1);
      `checkh(b_rd[0], exp_b);
      `checkh(b_rd[1], exp_b);
    end
  end

  bus_if u_arr[3:1] ();
  assign u_arr[1].data = crc[14:0];
  assign u_arr[2].data = crc[29:15];
  assign u_arr[3].data = crc[44:30];
  bus_if u_mat[1:0][2:4] ();
  assign u_mat[0][2].data = crc[59:45];
  assign u_mat[0][3].data = '0;
  assign u_mat[0][4].data = '0;
  assign u_mat[1][2].data = '0;
  assign u_mat[1][3].data = '0;
  assign u_mat[1][4].data = crc[22:8];
  bus_if u_outer_port ();
  assign u_outer_port.data = crc[31:17];
  outer_if u_outer (.sub_port(u_outer_port));
  assign u_outer.sub.data = crc[48:34];
  logic [14:0] mat_resp;
  sub_ports u_ports (
      .i_arr(u_arr),
      .i_mat(u_mat),
      .oi(u_outer),
      .mat_resp(mat_resp)
  );
  always @(posedge clk) begin
    if (cyc >= 2) begin
      `checkh(u_arr[1].resp, crc[14:0] ^ 15'h11);
      `checkh(u_arr[2].resp, crc[29:15] ^ 15'h12);
      `checkh(u_arr[3].resp, crc[44:30] ^ 15'h13);
      `checkh(u_mat[0][2].resp, crc[59:45] ^ 15'h20);
      `checkh(u_mat[1][4].resp, crc[22:8] ^ 15'h21);
      `checkh(mat_resp, crc[22:8] ^ 15'h21);
      `checkh(u_outer.sub.resp, crc[48:34] ^ 15'h30);
      `checkh(u_outer_port.resp, crc[31:17] ^ 15'h31);
    end
  end

  logic [14:0] cfg_resp;
  cfg_unused #(
      .K(2)
  ) u_cfg (
      .seed(crc[14:0]),
      .resp(cfg_resp)
  );
  always @(posedge clk) begin
    if (cyc >= 2) begin
      `checkh(cfg_resp, (crc[14:0] + 15'd8) ^ 15'h0f);
    end
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    if (cyc == 10) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
