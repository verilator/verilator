// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

class Packet;
  bit [7:0] addr;
  bit [31:0] data;
  event done;
  time received_at;

  function new(bit [7:0] addr = 0, bit [31:0] data = 0);
    this.addr = addr;
    this.data = data;
  endfunction
  // Defined out of class: the consumer also compiles this source, and must use
  // the library's definition
  extern function string print();
  task send();
    #10;
    ->done;
  endtask
  task wait_done();
    @done;
    received_at = $time;
  endtask
endclass

function string Packet::print();
  return $sformatf("addr=%0h data=%0h", addr, data);
endfunction
