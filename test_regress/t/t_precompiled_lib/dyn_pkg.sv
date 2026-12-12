// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package dyn_lib_pkg;

  class waiter;
    int unsigned req = 0;
    int unsigned ack = 0;

    task start();
      fork
        forever begin
          wait (req > ack);
          ack++;
        end
      join_none
    endtask
  endclass

endpackage
