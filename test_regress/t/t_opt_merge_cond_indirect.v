// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

interface ifc;
  int id;
  int v = 0;
endinterface

module sub (
    input clk,
    input en,
    ifc i
);
  /*verilator no_inline_module*/

  // Not a context import, so the functions of the instances can combine
  import "DPI-C" function int snoop(int id);  // Returns 'v' of interface 'id'

  int q = 0;

  always @(posedge clk) begin
    int seen;
    // The functions of the instances combine, and 'i.v' becomes an indirect
    // variable. It is read by DPI, so neither 'if' can move across the call.
    if (en) q = i.v + 1;
    seen = snoop(i.id);
    if (en) i.v = q;
    `checkd(seen, en ? q - 1 : q);
  end
endmodule

module t;

  logic clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;

  ifc i1 ();
  ifc i2 ();
  initial begin
    i1.id = 1;
    i2.id = 2;
  end

  function automatic int getV(int id);
    return id == 1 ? i1.v : i2.v;
  endfunction
  export "DPI-C" function getV;

  sub s1 (
      .clk,
      .en(cyc[0]),
      .i(i1)
  );
  sub s2 (
      .clk,
      .en(cyc[0]),
      .i(i2)
  );

  initial begin
    #300;
    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
