// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

import "DPI-C" context function int vpi_get_int(input string name);
import "DPI-C" context function void vpi_force_int(input string name, input int value);
import "DPI-C" context function void vpi_release_int(input string name);

module t (
    input clk
);

  logic [7:0] arr[3]  /*verilator forceable*/;
  logic [7:0] arr2d[2][2];
  wire [7:0] net[2];
  logic [7:0] copy_src[2];
  logic [7:0] copy[2];
  logic [7:0] src = 8'h40;
  string scope = $sformatf("%m");
  int cyc = 0;
  logic assigned;

  assign net[0] = 8'(cyc);
  assign net[1] = 8'(cyc + 1);
  assign copy_src[0] = 8'(cyc);
  assign copy_src[1] = 8'h22;  // Constant, so only writing 'copy' can drop its force
  always_comb copy = copy_src;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    src <= src + 8'h3;
    for (int i = 0; i < 3; ++i) arr[i] <= 8'(cyc * 4 + i);
    for (int i = 0; i < 4; ++i) arr2d[i/2][i%2] <= 8'(cyc * 4 + i);
    // verilator lint_off IEEEMAYDEPRECATE
    if (cyc == 1) assign assigned = 1'b1;  // Any procedural assign reruns the force pass
    // verilator lint_on IEEEMAYDEPRECATE
    if (cyc == 2) begin
      force arr[1] = src;
      force arr2d[1][0][3:0] = 4'hf;
      force net[1] = 8'h55;
      force copy[1] = 8'h77;
    end
    if (cyc == 5) begin
      release arr[1];
      release arr2d[1][0][3:0];
      release net[1];
      release copy[1];
    end
    if (cyc == 9) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  always @(negedge clk) begin
    if (cyc >= 3 && cyc <= 5) begin
      `checkh(arr[1], src);
      `checkh(arr2d[1][0][3:0], 4'hf);
      `checkh(net[1], 8'h55);
      `checkh(copy[1], 8'h77);
    end
    if (cyc >= 1) `checkh(arr[0], 8'(cyc * 4 - 4));
    if (cyc >= 1) `checkh(arr[2], cyc == 7 ? 8'he1 : 8'(cyc * 4 - 2));
    foreach (arr[i]) `checkh(vpi_get_int($sformatf("%s.arr[%0d]", scope, i)), 32'(arr[i]));
    `checkh(vpi_get_int({scope, ".arr2d[1][0]"}), 32'(arr2d[1][0]));
    `checkh(vpi_get_int({scope, ".net[1]"}), 32'(net[1]));
    `checkh(vpi_get_int({scope, ".copy[1]"}), 32'(copy[1]));
    if (cyc == 6) vpi_force_int({scope, ".arr[2]"}, 32'he1);
    if (cyc == 7) vpi_release_int({scope, ".arr[2]"});
  end

endmodule
