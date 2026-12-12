// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// The library's constraint c_x on 'x' is invisible here, and c_u does not reference 'x'
class u_only extends libp::Base;
  constraint c_u {u == 1;}
endclass

module t;
  initial begin
    automatic u_only o = new;
    void'(o.randomize());
  end
endmodule
