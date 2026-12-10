// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2003 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: got=%0d exp=%0d\n", `__FILE__, `__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
    input clk
);

  reg [43:0] mi;
  reg [5:0] index;
  integer indexi;
  reg read;

  initial begin
    // Static
    mi = 44'b01010101010101010101010101010101010101010101;
    if (mi[0] !== 1'b1) $stop;
    if (mi[1-:2] !== 2'b01) $stop;
`ifdef VERILATOR
    // verilator lint_off SELRANGE
    if (mi[-1] !== 1'bx && mi[-1] !== 1'b0) $stop;
    if (mi[0-:2] !== 2'b1x && 1'b0) $stop;
    if (mi[-1-:2] !== 2'bxx && 1'b0) $stop;
    // verilator lint_on SELRANGE
`else
    if (mi[-1] !== 1'bx) $stop;
    if (mi[0-:2] !== 2'b1x) $stop;
    if (mi[-1-:2] !== 2'bxx) $stop;
`endif
  end

  initial begin
    logic [4:0] a;
    a = 5'b11000;
`ifdef VERILATOR
    // Reversed part select is an error in other simulators, Verilator swaps the bounds
    // verilator lint_off SELRANGE
    if (a[0:2] !== a[2:0]) $stop;
    if (a[1:2] !== a[2:1]) $stop;
    begin
      // verilator lint_off ASCRANGE
      logic [1:5] asc;
      // verilator lint_on ASCRANGE
      logic [3:0][7:0] pack;
      struct packed {logic [6:0] hi; logic [8:0] lo;} st;
      asc = 5'b11000;
      pack = 32'h12345678;
      st = 16'hbeef;
      if (asc[2:1] !== asc[1:2]) $stop;
      if (asc[4:2] !== asc[2:4]) $stop;
      if (pack[2:1] !== pack[1:2]) $stop;
      if (st[5:2] !== st[2:5]) $stop;
    end
    // verilator lint_on SELRANGE
`endif
  end

  // Out-of-range read of a 2-state vector is 0, never x or a random value (IEEE 1800-2023 11.5.1)
  initial begin
    bit [6:0] vec;
    bit [2:0] idx;
    bit b1;
    bit b2;
    vec = 7'h55;
    for (int i = 0; i < 8; ++i) begin
      idx = 3'(i);
      b1 = vec[idx];
      b2 = vec[idx];
      `checkd(b1, i < 7 ? 1'(7'h55 >> i) : 1'b0);
      `checkd(b2, b1);
    end
  end

  initial begin
    bit [8:2] vec;
    integer idx;
    bit b1;
    bit b2;
    vec = 7'h55;
    for (idx = -2; idx < 12; ++idx) begin
      b1 = vec[idx];
      b2 = vec[idx];
      `checkd(b1, (idx >= 2 && idx <= 8) ? 1'(7'h55 >> (idx - 2)) : 1'b0);
      `checkd(b2, b1);
    end
  end

  integer cyc;
  initial cyc = 1;
  always @(posedge clk) begin
    if (cyc != 0) begin
      cyc <= cyc + 1;
      if (cyc == 1) begin
        mi = 44'h123;
      end
      if (cyc == 2) begin
        index = 6'd43;
        indexi = 43;
      end
      if (cyc == 3) begin
        read = mi[index];
        if (read !== 1'b0) $stop;
        read = mi[indexi];
        if (read !== 1'b0) $stop;
      end
      if (cyc == 4) begin
        index = 6'd44;
        indexi = 44;
      end
      if (cyc == 5) begin
        read = mi[index];
        $display("-Illegal read value: %x", read);
        //if (read!==1'b1 && read!==1'bx) $stop;
        read = mi[indexi];
        $display("-Illegal read value: %x", read);
        //if (read!==1'b1 && read!==1'bx) $stop;
      end
      if (cyc == 6) begin
        indexi = -1;
      end
      if (cyc == 7) begin
        read = mi[indexi];
        $display("-Illegal read value: %x", read);
        //if (read!==1'b1 && read!==1'bx) $stop;
      end
      if (cyc == 10) begin
        $write("*-* All Finished *-*\n");
        $finish;
      end
    end
  end
endmodule
