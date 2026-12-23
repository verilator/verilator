// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);

// Alias array element `elem` to `item` and check constraint_mode is shared through both handles
`define check_alias(elem) \
    elem.broken.constraint_mode(0); \
    /* External item should still have constraint_mode set to 1 */ \
    elem = item; \
    `checkd(elem.broken.constraint_mode(), 1); \
    result = elem.randomize(); \
    `checkd(result, 0); \
    /* Setting constraint_mode through array element propagates to external item */ \
    elem.broken.constraint_mode(0); \
    `checkd(item.broken.constraint_mode(), 0); \
    result = item.randomize(); \
    `checkd(result, 1); \
    /* Setting constraint_mode through external item propagates to array element */ \
    item.broken.constraint_mode(1); \
    `checkd(elem.broken.constraint_mode(), 1); \
    result = elem.randomize(); \
    `checkd(result, 0);
// verilog_format: on

class Foo;
  rand int x;
endclass

class Bar extends Foo;
  rand int y;

  constraint cons_x {x > 0; x < 10;};
  constraint cons_y {y == 10;};
endclass

class Qux extends Bar;
  rand int z;
  rand Bar bar;
  constraint cons_z {z == x || z == y;};

  function new;
    bar = new;
  endfunction

  function void test;
    logic[1:0] ok = 0;
    cons_x.constraint_mode(1);
    if (cons_x.constraint_mode == 0) $stop;
    cons_y.constraint_mode(0);
    if (cons_y.constraint_mode == 1) $stop;
    bar.cons_x.constraint_mode(0);
    if (bar.cons_x.constraint_mode == 1) $stop;
    for (int i = 0; i < 20; ++i) begin
      x = 11;
      y = 12;
      z = 13;
      bar.x = 8;
      bar.y = 9;
      void'(randomize());
      if (x <= 0 || x >= 10) $stop;
      if (y != 10 && y != 12) ok[0] = 1;
      if (z != x && z != y) $stop;
      if (bar.x <= 0 || bar.x >= 10) ok[1] = 1;
      if (bar.y != 10) $stop;
    end
    if (ok != 2'b11) $stop;
    constraint_mode(1);
    if (cons_x.constraint_mode != 1) $stop;
    if (cons_y.constraint_mode != 1) $stop;
    if (cons_z.constraint_mode != 1) $stop;
    x = 14;
    y = 15;
    z = 16;
    void'(randomize());
    if (x <= 0 || x >= 10) $stop;
    if (y != 10) $stop;
    if (z != x && z != y) $stop;
  endfunction
endclass

class item_t;
  rand logic [3:0] value;
  constraint rule { value == 1; }
  constraint broken { value == 2; }
endclass

module t;
  item_t item = new;
  int result = 0;

  initial begin
    automatic logic[1:0] ok = 0;
    automatic int res;
    automatic Qux qux = new;
    automatic Bar bar = qux;

    qux.test;

    qux.bar.constraint_mode(1);
    bar.cons_y.constraint_mode(1);
    if (bar.cons_y.constraint_mode == 0) $stop;
    qux.cons_z.constraint_mode(0);
    if (qux.cons_z.constraint_mode == 1) $stop;
    qux.bar.cons_y.constraint_mode(0);
    if (qux.bar.cons_y.constraint_mode == 1) $stop;
    for (int i = 0; i < 20; ++i) begin
       qux.x = 17;
       qux.y = 18;
       qux.z = 19;
       qux.bar.x = 20;
       qux.bar.y = 10;
       void'(bar.randomize());
       if (qux.x <= 0 || qux.x >= 10) $stop;
       if (qux.y != 10 && qux.y != 12) $stop;
       if (qux.z != qux.x && qux.z != qux.y) ok[0] = 1;
       if (qux.bar.x <= 0 || qux.bar.x >= 10) $stop;
       if (qux.bar.y != 10) ok[1] = 1;
       res = qux.randomize() with {z == 100;};
       if (qux.z != 100) $stop;
    end
    if (ok != 2'b11) $stop;
  end

  initial begin
    item_t rows[int][];
    automatic int bank = 7;
    rows[bank] = new[1];
    rows[bank][0] = new;
    `check_alias(rows[bank][0])
  end

  initial begin
    item_t fixed[2];
    automatic int i = 1;
    fixed[i] = new;
    `check_alias(fixed[i])
  end

  initial begin
    item_t queue[$];
    automatic item_t temp = new;
    queue.push_back(temp);
    `check_alias(queue[0])
  end

  initial begin
    item_t assoc[string];
    assoc["x"] = new;
    `check_alias(assoc["x"])
  end

  initial begin
    item_t wild[*];
    automatic int i = 1;
    wild[i] = new;
    `check_alias(wild[i])
  end

  initial begin
    #1;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
