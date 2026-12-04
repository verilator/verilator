// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2019 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  task scalar_arg(int value);
  endtask

  import "DPI-C" function void dpii_open_arg(input int h[]);

  initial begin
    int i;

    i = {} + 1;

    i = {};

    scalar_arg({});

    dpii_open_arg({});

    $write("*-* All Finished *-*\n");
    $finish;
  end

  class Cls;
  endclass

  initial begin
    Cls cq[$];
    cq = {cq, {}};
  end

  initial begin
    int qa[2][$];
    int q1[$], q2[$];
    int qq[$][$];
    bit c;
    qa = {{}, {}};
    qa = '{default: {}};
    qa = ({} == {}) ? qa : qa;
    qa = {c ? {} : q1, q2};
    qq = {c ? {} : q1, q2};
    qa = {c ? q1 : {}, q2};
    qq = {c ? q1 : {}, q2};
    qa = {c ? (c ? {} : q1) : q1, q2};
    qa = '{default: c ? {} : q1};
    q1 = {} ? q1 : q2;
    qq = {c ? (c ? {} : q1) : q1, q2};
    qq = {c ? q1 :
          (c ? q1 : {}), q2};
    q1 = c ? q1 : qq;
  end

  task ref_arg(ref int values[$]);
  endtask

  initial begin
    int values[$];
    bit choose;
    ref_arg({});
    ref_arg(choose ? {} : values);
  end
endmodule
