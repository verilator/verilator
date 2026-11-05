// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

class Derived extends override_notiming_pkg::Base;
  virtual task run();
    #1;  // Suspends, but the library's 'run' is not a coroutine
  endtask
endclass

module t;
  Derived d;
  initial begin
    d = new;
    d.run();
    $finish;
  end
endmodule
