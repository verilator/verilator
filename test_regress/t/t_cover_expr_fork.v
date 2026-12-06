// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t;
  int cnt = 0;
  task automatic myTask;
    fork
      begin
        bit x;
        if (!x) begin
          cnt++;
        end
        if (!$onehot(x)) begin
          cnt++;
        end
      end
    join_none
  endtask

  logic clk = 0;
  logic a = 0;

  function automatic logic funcOne();
    return 1'b1;
  endfunction

  logic rExpr = 0;
  always @(posedge clk)
    fork
      rExpr <= a ^ funcOne();
    join_none

  function automatic logic funcInv(input logic x);
    return ~x;
  endfunction

  logic rCase = 0;
  always @(posedge clk)
    fork
      case (funcInv(a))
        1'b1: rCase <= 1;
        default: rCase <= 0;
      endcase
    join_none

  initial begin
    myTask();
    #1;
    if (cnt != 2) $stop;

    // Function calls in a fork in an always block
    clk = 1;
    #1;
    `checkd(rExpr, 1'b1);
    `checkd(rCase, 1'b1);
    clk = 0;
    a = 1;
    #1;
    clk = 1;
    #1;
    `checkd(rExpr, 1'b0);
    `checkd(rCase, 1'b0);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
