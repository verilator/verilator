// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2019 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t;

  bit clk;
  always #5 clk = ~clk;

  integer cyc = 0;
  reg [63:0] crc;
  reg [63:0] sum;

  /*AUTOWIRE*/
  // Beginning of automatic wires (for undeclared instantiated-module outputs)
  wire [63:0] result;  // From test of Test.v
  // End of automatics
  Test test (.*);

  // Multi-bit iff condition is true when non-zero (IEEE 1800-2023 9.4.2.3)
  logic [1:0] wide_en = 2'b10;
  int wide_cnt = 0;
  // verilator lint_off WIDTHTRUNC
  always @(posedge clk iff wide_en) wide_cnt <= wide_cnt + 1;
  // Multi-bit iff condition that is false,
  logic [1:0] wide_off = 2'b00;
  int off_cnt = 0;
  always @(posedge clk iff wide_off) off_cnt <= off_cnt + 1;
  // verilator lint_on WIDTHTRUNC

  // Function call in iff condition of a delayed process, beside a plain edge on the same signal
  function automatic logic [1:0] f(input logic [1:0] x);
    return x;
  endfunction

  int negedge_cnt = 0;
  int negedge_iff_cnt = 0;
  always @(negedge clk) negedge_cnt <= negedge_cnt + 1;
  // verilator lint_off SIDEEFFECT
  always @(negedge clk iff (|f(wide_en))) negedge_iff_cnt <= #1 negedge_iff_cnt + 1;
  // verilator lint_on SIDEEFFECT

  // Wide (>64-bit) function return in iff condition
  function automatic logic [64:0] wide_fn(input logic [32:0] a);
    logic [64:0] tmp = 65'h1;
    if (tmp[0]) tmp = tmp ^ 65'((a == 33'h0) ? {3'h0, 64'h19056020410428b0, a} : 100'h1);
    return tmp;
  endfunction

  int wide_fn_iff_cnt = 0;
  // verilator lint_off SIDEEFFECT
  always @(posedge clk iff (|(32'(wide_fn(33'h0))))) wide_fn_iff_cnt <= wide_fn_iff_cnt + 1;
  // verilator lint_on SIDEEFFECT

  // Test loop
  always @(posedge clk) begin
`ifdef TEST_VERBOSE
    $write("[%0t] cyc==%0d crc=%x result=%x\n", $time, cyc, crc, result);
`endif
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    sum <= result ^ {sum[62:0], sum[63] ^ sum[2] ^ sum[0]};
    if (cyc == 0) begin
      // Setup
      crc <= 64'h5aef0c8d_d70a4497;
      sum <= '0;
    end
    else if (cyc < 10) begin
      sum <= '0;
    end
    else if (cyc == 99) begin
      $write("[%0t] cyc==%0d crc=%x sum=%x\n", $time, cyc, crc, sum);
      if (crc !== 64'hc77bb9b3784ea091) $stop;
      if (wide_cnt != cyc) $stop;
      if (off_cnt != 0) $stop;
      // The delayed NBA from the latest negedge updates after this posedge's active region
      // (IEEE 1800-2023 4.4.2.4)
      `checkd(negedge_cnt, cyc);
      `checkd(negedge_iff_cnt, cyc);
      `checkd(wide_fn_iff_cnt, cyc);
      // What checksum will we end up with (above print should match)
      `define EXPECTED_SUM 64'hd55eb7da9ba3354a
      if (sum !== `EXPECTED_SUM) $stop;
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule

module Test (
    input clk,
    input [63:0] crc,
    input [31:0] cyc,
    output wire [63:0] result
);

  wire enable = crc[32];
  wire [7:0] d = crc[7:0];


  logic [7:0] d0_r;
  always @(d iff enable) begin
    d0_r <= d;
  end

  logic [7:0] d1_r;
  always @(posedge d iff enable) begin
    d1_r <= d;
  end

  logic [7:0] d2_r;
  always @(negedge d iff enable) begin
    d2_r <= d;
  end

  logic [7:0] d3_r;
  always @(edge d iff enable) begin
    d3_r <= d;
  end

  wire reset = (cyc < 10);
  assert property (@(posedge clk iff enable) disable iff (reset) (crc != '0));

  // Aggregate outputs into a single result vector
  assign result = {32'h0, d3_r, d2_r, d1_r, d0_r};

endmodule
