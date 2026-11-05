// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// A class in the linking design only, as the library, built with --no-std, has none
class user_cls;
  function int get();
    return pkg_only::counter;
  endfunction
endclass

module t;
  initial begin
    automatic user_cls c = new;
    #1;
    `checkd(pkg_only::counter, 3);
    pkg_only::bump(4);
    `checkd(c.get(), 7);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
