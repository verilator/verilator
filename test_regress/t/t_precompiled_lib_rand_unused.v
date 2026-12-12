// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class my_packet extends nrp::packet;
  constraint c {data < 10;}
endclass

module t;
  initial begin
    automatic my_packet p = new;
    automatic int ok;
    for (int i = 0; i < 20; ++i) begin
      ok = p.randomize();
      `checkd(ok, 1);
      `checkd(p.data < 10, 1'b1);
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
