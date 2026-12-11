// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 BRDR LIFE and Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

class Sole;
  rand bit [1:0] arr[4];

  constraint uniq {unique {arr};}
endclass

class Large;
  rand bit [7:0] arr[128];

  constraint uniq {unique {arr};}
endclass

module t;
  initial begin
    automatic Sole sole = new;
    automatic Large at_limit = new;
    bit [255:0] seen;
    int ok;

    // Four distinct 2-bit values are a permutation of 0..3
    repeat (10) begin
      ok = sole.randomize();
      `checkd(ok, 1);
      foreach (sole.arr[i])
      foreach (sole.arr[j]) if (i != j) `checkh(sole.arr[i] == sole.arr[j], 1'b0);
    end

    ok = at_limit.randomize();
    `checkd(ok, 1);
    foreach (at_limit.arr[i]) begin
      `checkh(seen[at_limit.arr[i]], 1'b0);
      seen[at_limit.arr[i]] = 1'b1;
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
