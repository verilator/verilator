// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2025 Antmicro
// SPDX-License-Identifier: CC0-1.0

interface Ifc;
  logic s;
  logic arr[2];
endinterface

class Cls;
  task take_ref(ref logic s);
  endtask
endclass

module t;
  logic a;
  logic b = 1;
  Ifc ifc ();
  virtual Ifc vif;
  Cls cls = new;

  initial begin
    vif = ifc;
    force a = b;
    force ifc.s = b;
    force ifc.arr[0] = b;
    cls.take_ref(a);
    cls.take_ref(b);
    cls.take_ref(vif.s);
    cls.take_ref(vif.arr[0]);
    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
