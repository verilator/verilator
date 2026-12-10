// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got=\"%s\" exp=\"%s\"\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;

  class Cls;
    function void cs();
      // verilator no_inline_task
      string s;  // Localized
      $sscanf("Hello", "%s", s);
      `checks(s, "Hello");
    endfunction
  endclass

  task s1();
    string s;  // Not localized
    $sscanf("Hello", "%s", s);
    `checks(s, "Hello");
  endtask

  initial begin
    Cls c;
    c = new;
    s1();
    c.cs();
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
