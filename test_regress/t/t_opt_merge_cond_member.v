// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

class Cls;
  int value = 1;
endclass

class Item;
  bit value = 0;
endclass

interface ifc;
  int sig = 1;
endinterface

module t;
  ifc i ();

  initial begin : class_member
    Cls c1;
    Cls c2;
    c1 = new;
    c2 = c1;
    `checkd(c2.value, 1);
    c1.value = 0;
    `checkd(c1.value, 0);
    c1.value = 1;
    `checkd(c2.value, 1);
  end

  initial begin : merged_cond
    Item c1;
    Item c2;
    int x;
    int z;
    bit y;
    c1 = new;
    c2 = c1;
    c1.value = 1;
    x = c1.value ? 1 : 2;
    c2.value = c1.value & y;
    z = c1.value ? 3 : 4;
    `checkd(x, 1);
    `checkd(z, 4);
  end

  initial begin : vif_member
    virtual ifc vif;
    vif = i;
    `checkd(i.sig, 1);
    vif.sig = 0;
    `checkd(vif.sig, 0);
    vif.sig = 1;
    `checkd(i.sig, 1);
  end

  initial begin
    #1;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
