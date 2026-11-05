// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package sched_lib_pkg;

  class drv_base;
    int unsigned served = 0;

    task start_background();
      fork
        forever begin
          #3;
          served++;
        end
      join_none
    endtask

    task wait_served(int n);
      wait (served >= n);
    endtask

    virtual task body();
    endtask

    task run();
      start_background();
      body();
    endtask
  endclass

endpackage
