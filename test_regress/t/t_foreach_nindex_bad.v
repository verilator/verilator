// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2022 Wilson Snyder
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

module t;

  int array[2][2];

  initial begin
    foreach (array[i, j, badk, badl]);  // bad

    $stop;
  end

  typedef struct packed {logic [3:0] bits;} rec_t;
  typedef union packed {logic [3:0] bits; bit [3:0] other;} un_t;
  rec_t record;
  un_t overlay;

  initial begin
    foreach (record[i, extra]);
    foreach (overlay[i]);
  end

endmodule
