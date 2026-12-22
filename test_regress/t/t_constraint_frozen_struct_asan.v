// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 BRDR LIFE
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

typedef struct {
  rand bit [3:0] arr[2];
  rand bit [3:0] b;
} item_t;

class Items;
  rand item_t q[$];
  rand bit [3:0] x;
  constraint c {
    foreach (q[i]) q[i].b < 14;
    x == 3;
  }
endclass

module t;
  // A queue of structs with rand_mode off keeps its values, also after it shrinks
  initial begin
    automatic Items o = new;
    automatic item_t item;
    int ok;

    item.arr = '{5, 6};
    item.b = 7;
    repeat (200) o.q.push_back(item);
    o.q.rand_mode(0);
    ok = o.randomize();
    `checkd(ok, 1);
    `checkd(o.x, 3);
    foreach (o.q[i]) begin
      `checkd(o.q[i].arr[0], 4'd5);
      `checkd(o.q[i].arr[1], 4'd6);
      `checkd(o.q[i].b, 4'd7);
    end

    o.q = '{};
    o.q.push_back(item);
    ok = o.randomize();
    `checkd(ok, 1);
    `checkd(o.x, 3);
    `checkd(o.q.size(), 1);
    `checkd(o.q[0].arr[0], 4'd5);
    `checkd(o.q[0].arr[1], 4'd6);
    `checkd(o.q[0].b, 4'd7);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
