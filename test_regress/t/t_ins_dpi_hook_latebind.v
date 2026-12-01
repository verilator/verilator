// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// The binding is sampled at time zero, so paths written later hook nothing and final() warns

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module leaf (
    input logic [7:0] i,
    output logic [7:0] o
);
  logic [7:0] sig;
  assign sig = i + 8'h01;
  assign o = sig;
endmodule

module wrap_a (
    input logic [7:0] i,
    output logic [7:0] o
);
  leaf u (
      .i(i),
      .o(o)
  );
endmodule

module wrap_b (
    input logic [7:0] i,
    output logic [7:0] o
);
  leaf u (
      .i(i),
      .o(o)
  );
endmodule

module t;
  logic clk = 0;
  int cyc = 0;
  logic [7:0] ia = 8'h10, ib = 8'h20;
  logic [7:0] oa, ob;

  wrap_a a (
      .i(ia),
      .o(oa)
  );
  wrap_b b (
      .i(ib),
      .o(ob)
  );

  always #5 clk = ~clk;

  always @(posedge clk) begin
    `checkh(oa, ia + 8'h01);
    `checkh(ob, ib + 8'h01);
    ia <= ia + 8'h03;
    ib <= ib + 8'h05;
    cyc <= cyc + 1;
    if (cyc == 6) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
