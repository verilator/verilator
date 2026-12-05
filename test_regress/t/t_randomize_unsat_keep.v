// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Aditya Shevade
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// IEEE 1800-2023 18.6.3: when randomize() fails, the random variables keep their values
typedef struct {
  rand bit [6:0] a;
  bit [6:0] b;
} pair_t;

class Base;
  rand bit [4:0] bu;
endclass

class Keep extends Base;
  rand bit [6:0] c;
  rand bit [14:0] u;
  rand bit [6:0] da[];
  rand bit [6:0] q[$];
  rand pair_t st;
  static rand bit [6:0] su;
  bit bad;
  constraint k {bad -> c > 7'd100 && c < 7'd50;}
endclass

module t;
  task automatic check_kept(Keep o);
    `checkd(o.c, 7'd11);
    `checkd(o.u, 15'd12);
    `checkd(o.da.size(), 2);
    `checkd(o.da[1], 7'd14);
    `checkd(o.q.size(), 1);
    `checkd(o.q[0], 7'd15);
    `checkd(o.st.a, 7'd16);
    `checkd(Keep::su, 7'd17);
    `checkd(o.bu, 5'd18);
  endtask

  task automatic preset(Keep o);
    o.c = 7'd11;
    o.u = 15'd12;
    o.da = '{7'd13, 7'd14};
    o.q = '{7'd15};
    o.st.a = 7'd16;
    Keep::su = 7'd17;
    o.bu = 5'd18;
  endtask

  initial begin
    automatic Keep o = new;
    automatic int ok;
    automatic int changed = 0;
    o.bad = 1;
    preset(o);
    ok = o.randomize();
    `checkd(ok, 0);
    check_kept(o);
    ok = o.randomize(c, u);
    `checkd(ok, 0);
    check_kept(o);
    o.bad = 0;
    ok = o.randomize() with {c > 7'd120 && c < 7'd110;};
    `checkd(ok, 0);
    check_kept(o);
    repeat (20) begin
      ok = o.randomize();
      `checkd(ok, 1);
      if (o.u != 15'd12) changed = 1;
    end
    `checkd(changed, 1);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
