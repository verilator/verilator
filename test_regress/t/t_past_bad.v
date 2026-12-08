// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2018 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input d,
    input clk,
    input int num
);

  always @(posedge clk) begin
    if ($past(d, num)) $stop;  // IEEE 16.9.3 must be const
    if ($past(d, 0)) $stop;  // IEEE 16.9.3 must be >= 0
    if ($past(d, 10000)) $stop;  // TICKCOUNT
    if ($past(d, 32'h7fffffff)) $stop;
    if ($past(d, 32'h7ffffffe)) $stop;
    if ($past(d, 32'h7ffffffc)) $stop;
  end

  localparam int TICKS[1] = '{1};
  always @(posedge clk) begin
    if ($past(d, TICKS)) $stop;
  end

  real reals[2];
  string strings[2];
  typedef struct {int a;} unpacked_t;
  unpacked_t structs[2];
  chandle handle;
  always @(posedge clk) begin
    if ($stable(reals)) $stop;
    if ($changed(strings)) $stop;
    if ($stable(structs)) $stop;
  end
  assert property (@(posedge clk) $stable(handle));
endmodule
