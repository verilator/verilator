// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  int x;
  class Cls;
    function void cs();
      // verilator no_inline_task
      string s;  // Localized
      $sscanf("Hello", "%s", s);
      $display(s);
    endfunction
  endclass

  task s1();
    string s;  // Not localized
    $sscanf("Hello", "%s", s);
    $display(s);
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
