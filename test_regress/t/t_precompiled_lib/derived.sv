// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

`ifndef DERIVED_SV
`define DERIVED_SV

typedef enum {
  IDLE,
  START,
  STOP
} state_t;

class Derived extends Packet;
  function new(bit [7:0] addr = 0, bit [31:0] data = 0);
    this.addr = addr;
    this.data = data;
  endfunction
  function string derived_print();
    return {"derived: ", print()};
  endfunction
endclass

class DerivedDerived extends Derived;
  function new(bit [7:0] addr = 0, bit [31:0] data = 0);
    this.addr = addr;
    this.data = data;
  endfunction
  function string derived_print();
    return {"derived_derived: ", print()};
  endfunction
  function string derived_derived_print();
    return {"overloaded derived: ", print()};
  endfunction
endclass

`endif
