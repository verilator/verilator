// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkr(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got=%f exp=%f\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

typedef struct {
  int n;
  string s;
} rec_t;

interface ifc;
  int id;
  logic [94:0] w;
  logic [94:0] c;
  string s;
  real r;
`ifndef TEST_SAVABLE  // Not supported by --savable
  int q[$];
  rec_t rec;
`endif
endinterface

module sub (
    input clk,
    ifc i
);
  /*verilator no_inline_module*/

  // The functions of the instances differ only in the variables of their interface.
  // They combine, and access those through indirect variables.
  always @(posedge clk) begin
    i.w = 95'(i.id) * 95'h4000_0001_0000_0000_0000_0001;
    i.c = 95'h7123_4567_89ab_cdef_fedc_ba98;
    i.s = $sformatf("s%0d", i.id);
    i.r = i.id * 1.5;
`ifndef TEST_SAVABLE
    i.q.push_back(i.id);
    i.rec.n = i.id;
    i.rec.s = i.s;
`endif
  end
endmodule

module t (
    input clk
);

  ifc i1 ();
  ifc i2 ();
  initial begin
    i1.id = 1;
    i2.id = 2;
  end

  sub s1 (
      .clk,
      .i(i1)
  );
  sub s2 (
      .clk,
      .i(i2)
  );

  int cyc = 0;
  always @(negedge clk) begin
    cyc <= cyc + 1;
    `checkh(i1.w, {1'b1, 30'd1, 64'd1});
    `checkh(i2.w, {1'b0, 30'd2, 64'd2});
    `checkh(i1.c, 95'h7123_4567_89ab_cdef_fedc_ba98);
    `checkh(i2.c, 95'h7123_4567_89ab_cdef_fedc_ba98);
    `checks(i1.s, "s1");
    `checks(i2.s, "s2");
    `checkr(i1.r, 1.5);
    `checkr(i2.r, 3.0);
`ifndef TEST_SAVABLE
    `checkh(i1.q.size(), cyc + 1);
    `checkh(i2.q.size(), cyc + 1);
    `checkh(i1.q[cyc], 1);
    `checkh(i2.q[cyc], 2);
    `checkh(i1.rec.n, 1);
    `checkh(i2.rec.n, 2);
    `checks(i1.rec.s, "s1");
    `checks(i2.rec.s, "s2");
`endif
    if (cyc == 99) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
