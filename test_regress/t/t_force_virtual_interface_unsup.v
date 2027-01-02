// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Rahul Prashanth
// SPDX-License-Identifier: CC0-1.0

interface bus_if;
  logic s;
  logic [7:0] data;
endinterface

class holder;
  logic s;
endclass

module t;
  bus_if bus ();
  virtual bus_if vif;
  holder obj = new;

  initial begin
    vif = bus;
    force vif.s = 1'b1;
    release vif.s;
    force vif.data[3:0] = 4'hf;
    release vif.data[3:0];
    force obj.s = 1'b1;
    release obj.s;
    // verilator lint_off IEEEMAYDEPRECATE
    assign vif.data = 8'h5a;
    deassign vif.data;
    // verilator lint_on IEEEMAYDEPRECATE
  end
endmodule
