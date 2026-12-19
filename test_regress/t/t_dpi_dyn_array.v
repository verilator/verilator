// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  import "DPI-C" function int digits(input int values[3]);
  import "DPI-C" function void fill(output int values[3]);
  import "DPI-C" function void increment(inout int values[3]);

  int dynamic_values[];
  int queue_values[$];
  initial begin
    dynamic_values = '{1, 2, 3};
    queue_values = '{4, 5, 6};
    `checkd(digits(dynamic_values), 123);
    `checkd(digits(queue_values), 456);
    increment(dynamic_values);
    increment(queue_values);
    `checkd(digits(dynamic_values), 234);
    `checkd(digits(queue_values), 567);
    dynamic_values.delete();
    queue_values.delete();
    fill(dynamic_values);
    fill(queue_values);
    `checkd(digits(dynamic_values), 789);
    `checkd(digits(queue_values), 789);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
