// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

// Compiled with --top-module t, so 'wrap' is not part of the design and its
// instance of 't' goes away, while 't' instantiating itself must not.

module t #(
    parameter int W = 8,
    parameter bit TOP = 1
) (
    input logic [W-1:0] din,
    output logic [$clog2(W):0] cnt
);
  logic [W-1:0] stim;
  logic [W-1:0] d;
  assign d = TOP ? stim : din;

  if (W == 1) begin : g_leaf
    assign cnt = d;
  end
  else begin : g_node
    logic [$clog2(W)-1:0] lo;
    logic [$clog2(W)-1:0] hi;
    t #(.W(W / 2), .TOP(0)) u_lo (.din(d[W/2-1:0]), .cnt(lo));
    t #(.W(W / 2), .TOP(0)) u_hi (.din(d[W-1:W/2]), .cnt(hi));
    assign cnt = lo + hi;
  end

  if (TOP) begin : g_check
    initial begin
      stim = 8'b0000_0001; #1 `checkd(cnt, 1);
      stim = 8'b0110_1101; #1 `checkd(cnt, 5);
      stim = 8'b1111_1111; #1 `checkd(cnt, 8);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule

module wrap;
  logic [3:0] din = 4'b1011;
  logic [2:0] cnt;
  t #(.W(4), .TOP(0)) u_t (.din(din), .cnt(cnt));
  initial begin
    #1 `checkd(cnt, 3);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
