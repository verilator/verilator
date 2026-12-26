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
import "DPI-C" context function void vpi_put_int(input string name, input int value);
import "DPI-C" context function void vpi_force_int(input string name, input int value);
import "DPI-C" context function void vpi_release_int(input string name);

module t (
    input clk
);

  logic [6:0] arr[3:1]  /*verilator forceable*/;
  logic [6:0] arr2d[3:1][2:5];
  wire [6:0] net[2];
  logic [6:0] copy_src[2];
  logic [6:0] copy[2];
  logic [7:0] comb_src[2];
  logic [7:0] comb[2]  /*verilator forceable*/;
  wire [6:0] const_net[2]  /*verilator forceable*/;
  wire [6:0] vpi_net[2]  /*verilator forceable*/;  // Not forced by the design
  wire [6:0] rel_net[2]  /*verilator forceable*/;  // Only released by the design
  logic [6:0] src = 7'h40;
  string scope = $sformatf("%m");
  int cyc = 0;
  logic assigned;

  assign net[0] = 7'(cyc);
  assign net[1] = 7'(cyc + 1);
  assign const_net[0] = 7'h10;
  assign const_net[1] = 7'h11;
  assign vpi_net[0] = 7'h20;
  assign vpi_net[1] = 7'h21;
  assign rel_net[0] = 7'h30;
  assign rel_net[1] = 7'h31;
  assign copy_src[0] = 7'(cyc);
  assign copy_src[1] = 7'h22;
  always_comb copy = copy_src;
  assign comb_src[0] = 8'(cyc);
  assign comb_src[1] = 8'h23;
  always_comb comb = comb_src;

  always @(posedge clk) begin
    cyc <= cyc + 1;
    src <= src + 7'h3;
    foreach (arr[i]) arr[i] <= 7'(cyc * 4 + i);
    foreach (arr2d[i, j]) arr2d[i][j] <= 7'(cyc * 4 + i * 16 + j);
`ifdef TEST_ASSIGN
    // verilator lint_off IEEEMAYDEPRECATE
    if (cyc == 1) assign assigned = 1'b1;  // Must not change what VPI reads of forced elements
    // verilator lint_on IEEEMAYDEPRECATE
`endif
    if (cyc == 2) begin
      force arr[1] = src;
      force arr2d[2][4][3:0] = 4'hf;
      force net[1] = 7'h55;
      force copy[1] = 7'h77;
      force comb[1] = 8'h66;
      force const_net[1] = 7'h44;
    end
    if (cyc == 5) begin
      release arr[1];
      release arr2d[2][4][3:0];
      release net[1];
      release copy[1];
      release comb[1];
      release const_net[1];
      release rel_net[1];
    end
    // Overrides the VPI force of the same element
    if (cyc == 9) force arr[2] = 7'h2a;
    if (cyc == 11) release arr[2];
    if (cyc == 13) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  always @(negedge clk) begin
    if (cyc >= 3 && cyc <= 5) begin
      `checkh(arr[1], src);
      `checkh(arr2d[2][4][3:0], 4'hf);
      `checkh(net[1], 7'h55);
      `checkh(copy[1], 7'h77);
      `checkh(comb[1], 8'h66);
      `checkh(const_net[1], 7'h44);
    end
    `checkh(vpi_net[1], (cyc == 4 || cyc == 5) ? 7'h33 : 7'h21);
    `checkh(rel_net[1], (cyc == 4 || cyc == 5) ? 7'h33 : 7'h31);
    if (cyc >= 1) `checkh(arr[3], 7'(cyc * 4 - 1));
    case (cyc)
      0: ;
      7, 9: `checkh(arr[2], 7'h61);
      10, 11: `checkh(arr[2], 7'h2a);
      default: `checkh(arr[2], 7'(cyc * 4 - 2));
    endcase
    foreach (arr[i]) `checkh(vpi_get_int($sformatf("%s.arr[%0d]", scope, i)), 32'(arr[i]));
    foreach (arr2d[i, j]) begin
      `checkh(vpi_get_int($sformatf("%s.arr2d[%0d][%0d]", scope, i, j)), 32'(arr2d[i][j]));
    end
    `checkh(vpi_get_int({scope, ".net[1]"}), 32'(net[1]));
    `checkh(vpi_get_int({scope, ".copy[1]"}), 32'(copy[1]));
    foreach (comb[i]) `checkh(vpi_get_int($sformatf("%s.comb[%0d]", scope, i)), 32'(comb[i]));
    `checkh(vpi_get_int({scope, ".const_net[1]"}), 32'(const_net[1]));
    `checkh(vpi_get_int({scope, ".vpi_net[1]"}), 32'(vpi_net[1]));
    `checkh(vpi_get_int({scope, ".rel_net[1]"}), 32'(rel_net[1]));
    // Not forced by VPI, and the deposit is of the unforced value, so neither changes anything
    if (cyc == 3) vpi_release_int({scope, ".const_net[1]"});
    if (cyc == 4) vpi_put_int({scope, ".const_net[1]"}, 32'h11);
    if (cyc == 3) vpi_force_int({scope, ".vpi_net[1]"}, 32'h33);
    if (cyc == 4) vpi_put_int({scope, ".vpi_net[1]"}, 32'h21);
    if (cyc == 5) vpi_release_int({scope, ".vpi_net[1]"});
    if (cyc == 3) vpi_force_int({scope, ".rel_net[1]"}, 32'h33);
    if (cyc == 6) vpi_put_int({scope, ".rel_net[1]"}, 32'h31);
    if (cyc == 6) vpi_force_int({scope, ".arr[2]"}, 32'h61);
    if (cyc == 7) vpi_release_int({scope, ".arr[2]"});
    if (cyc == 8) vpi_force_int({scope, ".arr[2]"}, 32'h61);
  end

endmodule
