// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2025 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface ifc;
  int v;
endinterface

module GenericModule #(
    type T,
    type Y = int
) (
    interface a
);
  localparam int Y_BITS = $bits(Y);
  initial begin
    #1;
    if (a.v != 7) $stop;
  end
endmodule

module t;
  ifc inf_inst ();
  GenericModule #(string) genericModule (inf_inst);
  // Equal overrides, out of and in declaration order, then repeated
  GenericModule #(
      .Y(byte),
      .T(string)
  ) genericModule2 (inf_inst);
  GenericModule #(
      .T(string),
      .Y(byte)
  ) genericModule3 (inf_inst);
  GenericModule #(
      .T(string),
      .Y(byte)
  ) genericModule4 (inf_inst);
  initial begin
    inf_inst.v = 7;
    `checkd(genericModule.Y_BITS, 32);
    `checkd(genericModule2.Y_BITS, 8);
    `checkd(genericModule3.Y_BITS, 8);
    `checkd(genericModule4.Y_BITS, 8);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
