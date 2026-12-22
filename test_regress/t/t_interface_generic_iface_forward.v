// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 PlanV GmbH
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface ifc #(
    parameter int PARAM = 1
);
  logic [PARAM-1:0] v;
endinterface

module leaf (
    interface d
);
  initial begin
    #1;
    `checkd(d.v, 13);
    `checkd(d.PARAM, 5);
  end
endmodule

module mid2 (
    interface c
);
  leaf leaf_i (.d(c));
endmodule

module mid1 (
    interface b
);
  mid2 mid2_i (.c(b));
endmodule

interface ifc_mp;
  logic [6:0] data;
  modport src_mp(input data);
  modport dst_mp(output data);
endinterface

module copy_generic (
    interface.dst_mp o,
    interface.src_mp i
);
  assign o.data = i.data;
endmodule

module copy_typed (
    ifc_mp.dst_mp o,
    ifc_mp.src_mp i
);
  copy_generic copy_i (
      .o(o),
      .i(i)
  );
endmodule

module read_generic (
    interface p,
    output logic [6:0] o
);
  assign o = p.data;
endmodule

module read_typed (
    ifc_mp p,
    output logic [6:0] o
);
  read_generic read_i (
      .p(p),
      .o(o)
  );
endmodule

module check_generic (
    interface p,
    input int exp_param
);
  initial begin
    #1;
    `checkd(p.PARAM, exp_param);
  end
endmodule

module check_typed (
    ifc p,
    input int exp_param
);
  check_generic check_i (
      .p(p),
      .exp_param(exp_param)
  );
endmodule

module t;
  ifc #(.PARAM(5)) a ();
  mid1 mid1_i (.b(a));
  initial begin
    a.v = 13;
    #10;
    $write("*-* All Finished *-*\n");
    $finish;
  end

  // Typed interface ports forwarded to generic interface ports
  ifc_mp src ();
  ifc_mp dst ();
  logic [6:0] rd;
  copy_typed copy_typed_i (
      .o(dst),
      .i(src)
  );
  read_typed read_typed_i (
      .p(dst),
      .o(rd)
  );
  ifc #(.PARAM(3)) a3 ();
  ifc #(.PARAM(7)) a7 ();
  check_typed check_typed3_i (
      .p(a3),
      .exp_param(3)
  );
  check_typed check_typed7_i (
      .p(a7),
      .exp_param(7)
  );
  initial begin
    for (int n = 0; n < 4; ++n) begin
      src.data = 7'(n * 37 + 5);
      #1;
      `checkd(dst.data, 7'(n * 37 + 5));
      `checkd(rd, 7'(n * 37 + 5));
    end
  end
endmodule
