// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
// verilog_format: on

class Cls;
  rand int length;
endclass

module t;

  int rand_result, v1, v2;
  string s;

  initial begin
    // Short-circuiting must prevent dereferencing a null handle in get_randstate()
    Cls n;
    Cls c;
    int cond;
    n = null;
    c = new;
    cond = 0;
`ifdef VERILATOR
    cond = $c32("0");
`endif
    if (cond != 0) n = new;
    if (!(n == null || n.get_randstate() != "")) `stop;
    if (n != null && n.get_randstate() != "") `stop;
    if (c == null || c.get_randstate() == "") `stop;
    if (!(c != null && c.get_randstate() != "")) `stop;
  end

  initial begin
    Cls c;
    c = new;

    s = c.get_randstate();

    rand_result = c.randomize();
    if (rand_result != 1) $stop;
    v1 = c.length;

    c.set_randstate(s);

    rand_result = c.randomize();
    if (rand_result != 1) $stop;
    v2 = c.length;

`ifdef VERILATOR  // About half of the other simulators fail at this
    if (v1 != v2) $stop;
`endif

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
