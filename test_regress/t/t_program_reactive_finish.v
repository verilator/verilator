// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Program threads resuming in the same Reactive region pass as $finish do
// not run after it

program t;
  initial begin
    fork
      begin
        #1;
        $write("*-* All Finished *-*\n");
        $finish;
      end
      begin
        #1;
        $write("Ran after finish\n");
      end
    join_none
  end
endprogram
