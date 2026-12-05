// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Vladimir Silyaev
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define STRINGIFY(x) `"x`"
`define TEST_TOP main
`define TB_HIER wddr_tb_top.u_phy_1x32
// verilog_format: on

module main;
  localparam int lp = 1;
  int idx = 2;
  int array[3][2][2];
  int r1;
  level1 myckt ();
  leaf arr[4:3] ();

  int form;
  initial begin
    $dumpfile(`STRINGIFY(`TEST_DUMPFILE));
    if ($value$plusargs("form=%d", form) == 0) $stop;
    // Each is run alone, see the .py file
    case (form)
      0: $dumpvars(0, array[0]);
      1: $dumpvars(0, array[0], array[1]);
      2: $dumpvars(0, array[0][0][0]);
      3: $dumpvars(0, array[idx]);
      4: $dumpvars(0, array[lp]);
      5: $dumpvars(0, dumptest.u1);
      6: $dumpvars(0, wddr_tb_top, wddr_tb_top.u_phy_1x32);
      7: $dumpvars(0, $root.testbench.DUT);
      8: $dumpvars(0, main.myckt);
      9: $dumpvars(0, top.mem.reg0);
      10: $dumpvars(1, `TEST_TOP);
      11: $dumpvars(1, arr[4]);
      12: $dumpvars(1, ddr_phy_1x32);
      13: $dumpvars(1, main.r1);
      14: $dumpvars(1, test2.test3);
      15: $dumpvars(1, test3.test4);
      16: $dumpvars(1, wddr_tb_top, `TB_HIER.u_phy_ch0.u_phy_ca.u_ca);
      17: $dumpvars(1, wddr_tb_top, `TB_HIER.u_phy_ch0.u_phy_dq0.u_dq);
      18: $dumpvars(2, test);
      19: $dumpvars(3, m2.c1, m1.mm1.c1);
      20: $dumpvars(5, main);
      default: $stop;
    endcase
    #1;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule

// Top modules
module dumptest;
  int v;
  level1 u1 ();
  leaf u2 ();
endmodule
module wddr_tb_top;
  int v;
  phy u_phy_1x32 ();
endmodule
module testbench;
  int v;
  level1 DUT ();
endmodule
module top;
  int v;
  regs mem ();
endmodule
module ddr_phy_1x32;
  int v;
  leaf u ();
endmodule
module test2;
  int v;
  level1 test3 ();
endmodule
module test3;
  int v;
  level1 test4 ();
endmodule
module test;
  int v;
  level1 u ();
endmodule
module m1;
  int v;
  m1_sub mm1 ();
endmodule
module m2;
  int v;
  level1 c1 ();
endmodule

// Instantiated modules
module phy;
  int v;
  phy_ch u_phy_ch0 ();
endmodule
module phy_ch;
  int v;
  phy_ca u_phy_ca ();
  phy_dq u_phy_dq0 ();
endmodule
module phy_ca;
  int v;
  leaf u_ca ();
endmodule
module phy_dq;
  int v;
  leaf u_dq ();
endmodule
module regs;
  int reg0;
  int reg1;
endmodule
module m1_sub;
  int v;
  level1 c1 ();
endmodule
module level1;
  int v;
  level2 l2 ();
endmodule
module level2;
  int v;
  level3 l3 ();
endmodule
module level3;
  int v;
  level4 l4 ();
endmodule
module level4;
  int v;
  leaf l5 ();
endmodule
module leaf;
  int v;
endmodule
