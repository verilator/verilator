// DESCRIPTION: Verilator: Verilog Test module for SystemVerilog 'alias'
//
// Simple bi-directional transitive alias test.
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2025 Antmicro
// SPDX-License-Identifier: CC0-1.0

module t (  /*AUTOARG*/
    // Inputs
    clk
);
  input clk;

  wire [31:0] a = 32'hdeadbeef;
  wire [31:0] b;

  alias a = a;
  alias a = b;
  alias b = a;

  wire [5:0] p;
  wire [3:0] q, r;
  alias p[5:2] = q;
  alias p[3:0] = r;

  always @(posedge clk) begin
`ifdef TEST_VERBOSE
    $write("a = %x, b = %x\n", a, b);
`endif
    if (b != 32'hdeadbeef) $stop;
    $write("*-* All Finished *-*\n");
    $finish;
  end

endmodule
