// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  int reports;
  function void hit();
    reports++;
  endfunction

  initial begin
    repeat (3) begin
      #1;
      assert #0 (0)
      else hit();
    end
    #1;
    `checkd(reports, 3);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
