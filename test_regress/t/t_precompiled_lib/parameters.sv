// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

class Box #(
    type T = int
);
  T value;

  function new(T value);
    this.value = value;
  endfunction

  function T get();
    return value;
  endfunction

  function void set(T value);
    this.value = value;
  endfunction
endclass

class Payload;
  bit [7:0] id;

  function new(bit [7:0] id = 0);
    this.id = id;
  endfunction
endclass

class Holder;
  Box #(Payload) m_box;
  Box #(int) m_count;

  function new();
    m_box = new(null);
    m_count = new(0);
  endfunction

  function Box#(Payload) get_box();
    return m_box;
  endfunction

  function int total();
    return m_count.get();
  endfunction
endclass
