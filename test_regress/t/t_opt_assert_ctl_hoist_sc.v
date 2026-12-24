// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Andy Tomlin
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
  input clk
);
  int cyc = 0;
  int fail_cnt;

  // Reading a SystemC input port may run user code that changes assertion control
  // between these assertions
  always_comb begin
    fail_cnt = 0;
    assert (cyc + int'(clk) != 1000)
    else fail_cnt = fail_cnt + 1;
    fail_cnt = fail_cnt + 2;
    assert (cyc - int'(clk) != 1000)
    else fail_cnt = fail_cnt + 10;
  end

  always @(posedge clk) begin
    ++cyc;
    `checkd(fail_cnt, 2);
    if (cyc == 3) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
