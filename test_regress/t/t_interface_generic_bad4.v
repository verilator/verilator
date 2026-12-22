// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2025 Antmicro
// SPDX-License-Identifier: CC0-1.0

interface ifc;
  int v;
endinterface

interface inf2;
  int k;
endinterface

module GenericModule (
    interface a,
    interface b
);
  int lv;
  initial begin
    #1;
    if (a.v != 7) $stop;
    if (b.k != 9) $stop;
  end
endmodule

module TypedArrayModule (
    ifc p[2]
);
  GenericModule genericModule (
      .a(p),
      .b(p)
  );
endmodule

module t;
  int inf_inst;
  inf2 inf_inst2 ();
  GenericModule genericModule (
      inf_inst,
      inf_inst2
  );
  GenericModule genericModule2 (
      .a(inf_inst2),
      .b(inf_inst2),
      .lv(inf_inst2)
  );
  ifc inf_arr[2] ();
  TypedArrayModule typedArrayModule (.p(inf_arr));
  initial begin
    inf_inst.v = 7;
    inf_inst2.k = 9;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
