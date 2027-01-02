// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Urja Sheth
// SPDX-License-Identifier: CC0-1.0

// Force with a RHS that reads a fork-local variable

`define stop $stop
`define checkh(gotv, expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);

module t;
  wire [2:0] xk;
  assign xk = 3'b101;

  initial begin
    fork
      begin
        automatic bit [2:0] tmp = 3'd6;
        force xk = tmp;
      end
    join
    #1;
    `checkh(xk, 3'd6);
    release xk;
    #1;
    `checkh(xk, 3'd5);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
