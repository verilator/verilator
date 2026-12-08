// DESCRIPTION: Verilator: Verilog Test module for Issue#1631
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2019 Julien Margetts
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv, expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: got=%0x exp=%0x\n", `__FILE__, `__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);

  localparam N = 4;

  wire [7:0] cval1[0:N-1];
  wire [7:0] cval2[N-1:0];
  wire [7:0] cval3[0:N-1];
  wire [7:0] cval4[N-1:0];

  wire [3:0] inc;

  assign inc = 4'b0001;

  COUNTER UCOUNTER1[N-1:0] (
      .clk(clk),
      .inc(inc),
      .o(cval1)  // Twisted
  );

  COUNTER UCOUNTER2[N-1:0] (
      .clk(clk),
      .inc(inc),
      .o(cval2)  // Matches
  );

  // verilator lint_off ASCRANGE
  COUNTER UCOUNTER3[0:N-1] (
      .clk(clk),
      .inc(inc),
      .o(cval3)  // Matches
  );

  COUNTER UCOUNTER4[0:N-1] (
      .clk(clk),
      .inc(inc),
      .o(cval4)  // Twisted
  );
  // verilator lint_on ASCRANGE

  // Each instance drives the corresponding row of the connected slice, from left to right.
  logic [6:0] slice_count = '0;
  always @(posedge clk) slice_count <= slice_count + 7'd1;
  wire [6:0] slice_data [2] = '{7'd23 + slice_count, 7'd61 - slice_count};
  wire [6:0] slice_asc [1:4][2];
  wire [6:0] slice_desc [8:5][2];
  wire [6:0] slice_offset [12:8][2];
  slice_source asc [1:0] (.data(slice_data), .value(slice_asc[2:3]));
  slice_source desc [1:0] (.data(slice_data), .value(slice_desc[7:6]));
  slice_source asc_offset [4:5] (.data(slice_data), .value(slice_offset[11:10]));
  for (genvar i = 0; i < 2; ++i) begin
    always @(negedge clk) begin
      `checkh(slice_asc[2+i][0], slice_data[i]);
      `checkh(slice_asc[2+i][1], ~slice_data[i]);
      `checkh(slice_desc[7-i][0], slice_data[i]);
      `checkh(slice_desc[7-i][1], ~slice_data[i]);
      `checkh(asc_offset[4+i].data, slice_data[i]);
      `checkh(slice_offset[11-i][0], slice_data[i]);
      `checkh(slice_offset[11-i][1], ~slice_data[i]);
    end
  end

  always @(posedge clk) begin
    if ((cval1[3] != cval2[0]) || (cval3[3] != cval4[0])) $stop;

    if ((cval1[0] + cval1[1] + cval1[2] + cval2[1] + cval2[2] + cval2[3] +
           cval3[0] + cval3[1] + cval3[2] + cval4[1] + cval4[2] + cval4[3]) != 0)
      $stop;

`ifdef TEST_VERBOSE
    $display("%d %d %d %d", cval1[0], cval1[1], cval1[2], cval1[3]);
    $display("%d %d %d %d", cval2[0], cval2[1], cval2[2], cval2[3]);
    $display("%d %d %d %d", cval3[0], cval3[1], cval3[2], cval3[3]);
    $display("%d %d %d %d", cval4[0], cval4[1], cval4[2], cval4[3]);
`endif

    if (cval1[0] + cval1[3] > 3) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule

module COUNTER (
    input clk,
    input inc,
    output reg [7:0] o
);

  initial o = 8'd0;  // No reset input

  always @(posedge clk) if (inc) o <= o + 1;

endmodule

module slice_source (
    input [6:0] data,
    output wire [6:0] value [2]
);
  assign value = '{data, ~data};
endmodule
