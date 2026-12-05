// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Vladimir Silyaev
// SPDX-License-Identifier: CC0-1.0

module t;
  hier h ();
  initial $dumpvars(1, h.x);  // In a hierarchical block
endmodule

module hier;  /*verilator hier_block*/
  int x;
endmodule
