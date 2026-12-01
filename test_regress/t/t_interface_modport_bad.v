// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2013 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

interface ifc;
  integer ok;
  integer bad;
  modport out_modport(output ok);
endinterface

module t;

  ifc itop ();

  counter_ansi c1 (
      .isub(itop),
      .i_value(4'h4)
  );
  sub_port c2 (
      .isub(itop),
      .imp(itop.out_modport)
  );

endmodule

module counter_ansi (
    ifc.oop_modport isub,  // Bad
    input logic [3:0] i_value
);
endmodule

module sub_leaf (
    ifc.out_modport isub
);
endmodule

module sub_port (
    ifc isub,
    ifc.out_modport imp
);
  integer v;
  sub_leaf u1 (.isub(isub.oop_modport));
  sub_leaf u2 (.isub(imp.out_modport));
  assign v = isub.out_modport.bad;
endmodule
