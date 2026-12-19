// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package event_lib_pkg;

  export "DPI-C" function lib_dpi_add;
  function int lib_dpi_add(int a, int b);
    return a + b;
  endfunction

  class notifier;
    event ev;
    event ev_alias;
    int unsigned fired = 0;

    task start();
      ev_alias = ev;
      fork
        forever begin
          @ev_alias;
          fired++;
        end
      join_none
    endtask

    task notify();
      #0;
      ->ev;
    endtask
  endclass

endpackage
