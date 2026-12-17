// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

`define STRINGIFY(x) `"x`"

// The values are only observed via the trace. Variables under 'tracing_off' are not traced.

module t;

  bit clk = 1'b0;
  always #5 clk = ~clk;

  logic [63:0] crc = 64'h5aef0c8d_d70a4497;
  int cyc = 0;
  always @(posedge clk) begin
    cyc <= cyc + 1;
    crc <= {crc[62:0], crc[63] ^ crc[2] ^ crc[0]};
    if (cyc == 99) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  initial begin
    $dumpfile(`STRINGIFY(`TEST_DUMPFILE));
    $dumpvars;
  end

  // Traced values computed via an untraced variable, and from each other
  logic [13:0] in1 = '0;
  always @(posedge clk) in1 <= crc[13:0];
  // verilator tracing_off
  wire [6:0] t1 = in1[6:0] * in1[13:7];
  // verilator tracing_on
  wire [6:0] z1a = t1 + 7'd1;
  wire [6:0] z1b = z1a ^ in1[6:0];

  // Traced value computed from a public variable
  logic [13:0] in2 = '0;
  always @(posedge clk) in2 <= crc[27:14];
  wire [6:0] p2  /*verilator public_flat_rd*/;
  assign p2 = in2[6:0] + in2[13:7];
  wire [6:0] z2 = p2 ^ in2[6:0];

  // Traced variable partly assigned continuously and partly by a clocked process, also used by
  // the design
  logic [10:0] in3 = '0;
  always @(posedge clk) in3 <= crc[38:28];
  logic [6:0] v3;
  assign v3[2:0] = in3[2:0] & in3[5:3];
  always @(posedge clk) v3[6:3] <= in3[9:6];
  wire [6:0] z3 = v3 - 7'd1;
  logic [6:0] acc3 = '0;
  always @(posedge clk) acc3 <= acc3 + v3;

  // Traced variable partly assigned continuously and partly by a clocked process
  logic [10:0] in4 = '0;
  always @(posedge clk) in4 <= crc[49:39];
  logic [6:0] v4;
  assign v4[2:0] = in4[2:0] | in4[5:3];
  always @(posedge clk) v4[6:3] <= in4[9:6];

  // Traced value computed from a combinational loop of untraced variables
  logic [14:0] in5 = '0;
  always @(posedge clk) in5 <= crc[14:0] ^ crc[63:49];
  // verilator lint_off UNOPTFLAT
  // verilator tracing_off
  wire [6:0] x5;
  wire [6:0] y5;
  // verilator tracing_on
  assign x5 = in5[0] ? y5 : in5[7:1];
  assign y5 = in5[0] ? in5[14:8] : x5;
  // verilator lint_on UNOPTFLAT
  wire [6:0] z5 = y5 + 7'd3;

  // Combinational loop through a traced variable
  logic [14:0] in6 = '0;
  always @(posedge clk) in6 <= crc[52:38];
  // verilator lint_off UNOPTFLAT
  wire [6:0] x6;
  // verilator tracing_off
  wire [6:0] y6;
  // verilator tracing_on
  assign x6 = in6[0] ? y6 : in6[7:1];
  assign y6 = in6[0] ? in6[14:8] : x6;
  // verilator lint_on UNOPTFLAT

endmodule
