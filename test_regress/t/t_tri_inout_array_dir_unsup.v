// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  wire [6:0] reverse_rows [1:2][0:2][4:5];
  wire [6:0] sliced_rows [3:0][1:0];

  array_port instance_array [1:0] (.pad(reverse_rows));
  array_port slice_direction (.pad(sliced_rows[3:1]));
endmodule

module array_port (
    inout wire [6:0] pad [0:2][1:0]
);
endmodule
