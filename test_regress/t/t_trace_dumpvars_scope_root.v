// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Vladimir Silyaev
// SPDX-License-Identifier: CC0-1.0

`define STRINGIFY(x) `"x`"

module t (
    input int in
);
  int cyc = 0;
  sub s (.*);

  initial begin
    $dumpfile(`STRINGIFY(`TEST_DUMPFILE));
    $dumpvars(1, $root);  // Only the primary inputs and outputs
    $dumpvars(0, $root.in);  // A primary input
  end

  always #5 begin
    ++cyc;
    if (cyc == 3) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule

module sub (
    input int cyc
);
  int value;
  always_comb value = cyc + 1;
endmodule
