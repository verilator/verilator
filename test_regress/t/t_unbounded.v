// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2014 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;

  parameter int UNB  /*verilator public_flat_rw*/ = $;
  localparam int UNB2 = $;
  localparam SIX = 6;

  int q[$] = '{1, 2, 3};

  initial begin
    if ($bits($isunbounded(0)) !== 1) $stop;
    if ($isunbounded(0) !== 1'b0) $stop;
    if ($isunbounded(SIX) !== 0) $stop;
    if ($isunbounded($) !== 1) $stop;
    if ($isunbounded(UNB) !== 1) $stop;
    if ($isunbounded(UNB2) !== 1) $stop;
    if (($isunbounded(UNB) ? 5 : UNB) !== 5) $stop;
    if (q[UNB] !== 3) $stop;
    if (q[UNB-1] !== 2) $stop;
    if (q[1:UNB] != '{2, 3}) $stop;
    if (!(SIX inside {[3:UNB]})) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
