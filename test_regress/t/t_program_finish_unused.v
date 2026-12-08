// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// A program that is not instantiated does not end the simulation (IEEE 1800-2023 24.7).

program unused;
  initial $write("unused\n");
endprogram

module t;
  initial begin
    #100;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
