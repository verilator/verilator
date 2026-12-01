// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Vladimir Silyaev
// SPDX-License-Identifier: CC0-1.0

module t;
  int idx;
  struct packed {logic x;} st;
  struct {int x;} ust;
  sub s ();
  sub arr[2] ();
  initial begin
    $dumpvars(1, nosuch);  // Not found
    $dumpvars(1, s.nosuch);  // Not found under an instance
    $dumpvars(1, arr[2]);  // Out of range
    $dumpvars(1, arr[idx]);  // Index of an instance is not constant
    $dumpvars(1, idx.x);  // Not a struct
    $dumpvars(1, idx[0][0]);  // Not an array
    $dumpvars(1, st.nosuch);  // Not a member
    $dumpvars(1, ust[0]);  // Not an array
  end
endmodule

module sub;
  int x;
endmodule
