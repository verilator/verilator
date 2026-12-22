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
  integer cyc = 1;

  assert property (@(posedge clk) 0 until 1) results[1].passs++;
  else results[1].fails++;

  assert property (@(posedge clk) 1 until 0) results[2].passs++;
  else results[2].fails++;

  assert property (@(posedge clk) cyc < 5 until cyc >= 5) results[3].passs++;
  else results[3].fails++;

  assert property (@(posedge clk) cyc % 3 == 0 until cyc % 5 == 0) results[4].passs++;
  else results[4].fails++;

  assert property (@(posedge clk) cyc % 3 != 0 until_with cyc % 4 != 0) results[5].passs++;
  else results[5].fails++;

  assert property (@(posedge clk) 0 s_until 1) results[6].passs++;
  else results[6].fails++;

  assert property (@(posedge clk) cyc < 5 s_until cyc >= 5) results[7].passs++;
  else results[7].fails++;

  assert property (@(posedge clk) cyc % 3 == 0 s_until cyc % 5 == 0) results[8].passs++;
  else results[8].fails++;

  // Check that s_until accepts immediately when RHS is true, even if LHS is false.
  assert property (@(posedge clk) cyc % 2 == 0 s_until 1) results[9].passs++;
  else results[9].fails++;

  // Check that s_until_with requires LHS when RHS is true on the same tick.
  assert property (@(posedge clk) 0 s_until_with 1) results[10].passs++;
  else results[10].fails++;

  assert property (@(posedge clk) 1 s_until_with cyc >= 5) results[11].passs++;
  else results[11].fails++;

  assert property (@(posedge clk) cyc <= 5 s_until_with cyc >= 5) results[12].passs++;
  else results[12].fails++;

  assert property (@(posedge clk) cyc < 5 s_until_with cyc >= 5) results[13].passs++;
  else results[13].fails++;

  always @(edge clk) begin
    ++cyc;
    if (cyc == MAX) begin
      expected = '{0, 7};
      `checkp(results[1], expected);
      // results[2] shouldn't be initialized
      expected = '{0, 7};
      `checkp(results[3], expected);
      expected = '{5, 2};
      `checkp(results[4], expected);
      expected = '{2, 5};
      `checkp(results[5], expected);
      expected = '{0, 7};
      `checkp(results[6], expected);
      expected = '{0, 7};
      `checkp(results[7], expected);
      expected = '{5, 2};
      `checkp(results[8], expected);
      expected = '{0, 7};
      `checkp(results[9], expected);
      expected = '{7, 0};
      `checkp(results[10], expected);
      expected = '{0, 7};
      `checkp(results[11], expected);
      expected = '{4, 3};
      `checkp(results[12], expected);
      expected = '{7, 0};
      `checkp(results[13], expected);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
