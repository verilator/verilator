// DESCRIPTION: Verilator: Verilog Test module for SystemVerilog 'alias'
//
// Alias width check error test.
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2025 Antmicro
// SPDX-License-Identifier: CC0-1.0

module t (  /*AUTOARG*/
    // Inputs
    clk
);
  input clk;

  wire [1:0] a;
  wire [2:0] b;

  alias a = b;

  wire [7:0] c;
  wire [2:0] d, e;
  alias c[6:0] = {d, e};

  wire [3:0] oor_a;
  wire [3:0] oor_b;
  alias oor_a[5:2] = oor_b;
  wire [5:2] oor_c;
  alias oor_c[3:0] = oor_b;
  wire [1:0] oor_d;
  alias oor_a[7:6] = oor_d;
  wire oor_e;
  alias oor_a[6] = oor_e;

endmodule
