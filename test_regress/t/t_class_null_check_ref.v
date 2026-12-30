// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Qualcomm Technologies, Inc. and/or its subsidiaries.
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Cls;
  int x;
endclass

module t;
  Cls h;
  Cls others[$];

  // Writes through 'r' after a delay, while the caller's handle to the object of 'r' changed
  task automatic write_later(ref int r);
    #10;
    r = 42;
  endtask

  initial begin
    h = new;
    fork
      write_later(h.x);
    join_none
    #1;
    h = null;
    // New objects may reuse the memory of the object of 'r' if it was freed
    #1;
    repeat (16) begin
      automatic Cls c = new;
      others.push_back(c);
    end
    #20;
    foreach (others[i]) `checkd(others[i].x, 0);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
