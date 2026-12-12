// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package timing_lib_pkg;

  class drv_base;
    virtual task body();
    endtask
    task run();
      body();
    endtask
  endclass

endpackage
