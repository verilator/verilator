// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

typedef struct {
  rand int a;
  rand int b;
} pair_t;

class Assoc;
  rand pair_t items[int];
  rand int idx;
  constraint c_items {items[idx].a == 1;}
endclass

class Wildcard;
  rand pair_t items[*];
  rand int idx;
  constraint c_items {items[idx].a == 1;}
endclass

class QueueBack;
  rand pair_t items[$];
  rand int idx;
  constraint c_items {items[$-idx].a == 1;}
endclass

module t;
  initial begin
    automatic Assoc assoc = new;
    automatic Wildcard wild = new;
    automatic QueueBack queueBack = new;
    void'(assoc.randomize());
    void'(wild.randomize());
    void'(queueBack.randomize());
  end
endmodule
