// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkp(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%p exp=%p\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t;

  bit clk;
  assign #5 clk = ~clk;

  typedef struct {
    int fails;
    int passs;
  } result_t;

  result_t results[int];
  result_t expected;

  localparam MAX = 15;
  integer cyc = 0;

  assert property (@(posedge clk) disable iff (cyc == 5 || cyc > MAX) 1 ##1 cyc < 10)
    results[1].passs++;
  else results[1].fails++;

  assert property (@(posedge clk) disable iff (1) 1 ##1 0) results[2].passs++;
  else results[2].fails++;

  assert property (@(posedge clk) disable iff (0) 1 ##1 0) results[3].passs++;
  else results[3].fails++;

  always @(clk) begin
    ++cyc;
    if (cyc == MAX) begin
      expected = '{2, 2};
      `checkp(results[1], expected);
      // expected[2] shouldn't be initialized
      expected = '{6, 0};
      `checkp(results[3], expected);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
