// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface dflt_ifc;
  logic [7:0] v;
endinterface

// Reads its own partial update of a variable that is also driven from another scope, so the
// value read has the variable of the other scope as its default
module dflt (
    dflt_ifc b,
    input logic [3:0] p,
    input logic [3:0] p2,
    output logic [7:0] y
);
  /*verilator no_inline_module*/
  always @(*) begin
    b.v[3:0] = p;
    y = b.v;
    b.v[3:0] = p2;
  end
endmodule

interface sel_ifc;
  logic [11:0] v;
  logic [3:0] r2, r;
  // Both read in another scope, and both select the same driver from another scope
  assign r2 = v[3:0];
  assign r = v[3:0];
endinterface

module sel_wr (
    sel_ifc b,
    input logic [3:0] x1,
    input logic [3:0] x2
);
  /*verilator no_inline_module*/
  assign b.v[3:0] = x1 + x2;
endmodule

module sel_rd (
    sel_ifc b,
    output logic [3:0] s,
    output logic [3:0] s2
);
  /*verilator no_inline_module*/
  assign s = b.r + 4'd1;
  assign s2 = b.r2 + 4'd2;
endmodule

module t (
    input clk
);

  logic [11:0] cnt = 0;
  int cyc = 0;

  always @(posedge clk) begin
    cnt <= cnt * 7 + 13;
    cyc <= cyc + 1;
    if (cyc == 99) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  logic [7:0] dflt_y;
  dflt_ifc dflt_i ();
  assign dflt_i.v[7:4] = cnt[11:8];
  dflt u_dflt (
      dflt_i,
      cnt[3:0],
      cnt[7:4],
      dflt_y
  );
  always @(posedge clk) begin
    `checkh(dflt_y, {cnt[11:8], cnt[3:0]});
    `checkh(dflt_i.v, {cnt[11:8], cnt[7:4]});
  end

  logic [3:0] sel_s, sel_s2;
  sel_ifc sel_i ();
  assign sel_i.v[11:8] = cnt[11:8];
  sel_wr u_sel_wr (
      sel_i,
      cnt[3:0],
      cnt[7:4]
  );
  sel_rd u_sel_rd (
      sel_i,
      sel_s,
      sel_s2
  );
  // Variable index, so 'v' is not split
  wire sel_bit = sel_i.v[{2'd0, cnt[1:0]}];
  always @(posedge clk) begin
    `checkh(sel_s, cnt[3:0] + cnt[7:4] + 4'd1);
    `checkh(sel_s2, cnt[3:0] + cnt[7:4] + 4'd2);
    `checkh(sel_bit, 1'((cnt[3:0] + cnt[7:4]) >> cnt[1:0]));
  end

endmodule
