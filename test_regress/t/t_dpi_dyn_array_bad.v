// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

module t;
  import "DPI-C" function int digits(input int values[3]);

  byte dynamic_values[];
  byte queue_values[$];
  initial begin
    dynamic_values = '{1, 2, 3};
    queue_values = '{4, 5, 6};
    $display(digits(dynamic_values));
    $display(digits(queue_values));
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
