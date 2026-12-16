// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

module t;
  logic clk = 0;
  always #1 clk = ~clk;

  import "DPI-C" function int dpii_cost_fn(input int a);
  import "DPI-C" task dpii_cost_task(input int a);
  import "DPI-C" context task dpii_await_task();

  export "DPI-C" task dpix_suspendable;
  task automatic dpix_suspendable();
    @(posedge clk);
  endtask

  int cyc = 0;
  int c;
  always @(posedge clk) c <= dpii_cost_fn(cyc);
  always @(posedge clk) dpii_cost_task(cyc);
  always @(posedge clk) cyc <= cyc + 1;

  initial begin
    dpii_await_task();
    wait (cyc == 4);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule

`ifdef VERILATOR
`verilator_config
profile_data -hier-dpi "dpii_cost_fn" -cost 64'd500000
profile_data -hier-dpi "dpii_cost_task" -cost 64'd200000
profile_data -hier-dpi "dpii_await_task" -cost 64'd300000
`verilog
`endif
