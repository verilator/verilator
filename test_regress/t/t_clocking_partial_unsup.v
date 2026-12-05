// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

interface ifc (
    input bit clk
);
  typedef logic [6:0] word_t;
  word_t arr[3:1];
  clocking cb @(posedge clk);
    output arr;
  endclocking
endinterface

module t (
    input bit clk,
    input int index
);
  typedef logic [6:0] word_t;
  typedef word_t array_t[3:1];
  array_t arr;
  typedef struct {
    word_t hi;
    word_t lo;
    array_t nested;
  } pair_t;
  pair_t pair;
  clocking cb @(posedge clk);
    output arr, pair;
  endclocking
  ifc i (clk);
  virtual ifc vi = i;
  initial begin
    @(posedge clk);
    cb.arr[1] <= 7'h12;
    cb.arr[index][2:0] <= 3'h2;
    cb.arr[3:2] <= '{7'h12, 7'h34};
    cb.pair.lo <= 7'h12;
    cb.pair.nested[index] <= 7'h12;
    i.cb.arr[index] <= 7'h12;
    vi.cb.arr[index] <= 7'h12;
  end
endmodule
