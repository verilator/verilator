// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Vladimir Silyaev
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define STRINGIFY(x) `"x`"
`define TEST_TOP t
`define TB_HIER t.mem
// verilog_format: on

module t;
  localparam int LP = 1;
  typedef struct packed {
    logic [3:0] x;
    logic [3:0] y;
  } st_t;

  int idx = 1;
  int byconst[2];
  int bymulti[2][2][2];
  int byvar[2];
  int byparam[2];
  int unsel[2];
  int mem_big[7:100];  // Above --trace-max-array
  int mem_multi[2][100];
  logic [3:0] narrow = 4'd14;
  typedef struct {
    int x;
    int arr[3];
    int z;
  } ust_t;
  ust_t ust;
  ust_t ustarray[2];
  int nested[2][2];
  typedef union packed {
    logic [7:0] x;
    logic [7:0] y;
  } un_t;
  un_t unarray[2];
  // verilator tracing_off
  int notrace[2];
  // verilator tracing_on
  logic [4999:0] wide[2];  // Above --trace-max-width
  int branch[3];
  int branch_a;
  int branch_b;
  st_t st = 8'h12;
  st_t starray[2];
  sub arr[4:3] ();
  sub grid[2][2] ();
  for (genvar i = 0; i < 3; ++i) begin : gen
    sub gsub ();
  end
  mem_t mem ();
  ifc i1 ();
  ifc i2 ();
  ifuser user (.port(i1));

  initial begin
    $dumpfile(`STRINGIFY(`TEST_DUMPFILE));
    $dumpvars(0, byconst[0], byconst[1]);
    $dumpvars(0, bymulti[0][0][0]);
    $dumpvars(0, byvar[idx]);  // Not constant
    $dumpvars(0, byparam[LP]);
    $dumpvars(0, st.x);
    $dumpvars(0, starray[idx].y);  // Whole packed value
    for (int i = 10; i < 12; ++i) $dumpvars(0, mem_big[i]);
    $dumpvars(0, mem_big[101], mem_big[idx-100]);  // Out of range
    $dumpvars(0, mem_big[narrow+4'd3]);  // Wraps to 1, out of range
    $dumpvars(0, mem_multi[1][99]);
    $dumpvars(0, ust.arr[idx], ust.z);
    $dumpvars(0, ustarray[1].x);
    $dumpvars(0, nested[1][0]);
    $dumpvars(0, nested[1]);  // Holds the above
    $dumpvars(0, nested[1][1]);
    $dumpvars(0, unarray[1].y[2]);  // Whole packed value
    $dumpvars(0, notrace[1]);
    $dumpvars(0, mem_multi[0], wide[0]);  // Too big to trace
    // Alike branches, which must not be merged
    if (idx == 1) $dumpvars(0, branch_a);
    else $dumpvars(0, branch_b);
    if (idx == 1) $dumpvars(0, branch[1]);
    else $dumpvars(0, branch[2]);
    $dumpvars(1, arr[4]);
    $dumpvars(1, grid[LP][0]);
    $dumpvars(0, t.mem.reg0);  // Variable
    $dumpvars(1, `TEST_TOP.mem.u1, `TB_HIER.u2);
    $dumpvars(0, $root.other.u1);
    $dumpvars(3, other.u2, other.u3.deep);  // Under another top module
    #1;
    $write("*-* All Finished *-*\n");
    $finish;
  end
  for (genvar i = 0; i < 2; ++i) begin : dump
    initial #0 $dumpvars(1, gen[i*2].gsub);  // Index by genvar, after $dumpfile
  end
endmodule

module other;
  sub u1 ();
  sub u2 ();
  mid u3 ();
endmodule

interface ifc;
  int sel = 3;
  int unsel = 4;
endinterface

module ifuser (
    ifc port
);
  initial #0 $dumpvars(1, port.sel);  // Through an interface reference
endmodule

module mid;
  int unsel = 5;
  sub deep ();
endmodule

module mem_t;
  int reg0 = 6;
  int unsel = 7;
  sub u1 ();
  sub u2 ();
  sub u3 ();
endmodule

module sub;
  int value = 8;
endmodule
