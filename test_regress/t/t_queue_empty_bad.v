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

    i = int'({});

    scalar_arg({});

    dpii_open_arg({});

    $write("*-* All Finished *-*\n");
    $finish;
  end

  class Cls;
  endclass

  initial begin
    Cls cq[$];
    Cls ca[2];
    cq = {cq, {}};
    ca = {ca[0], {}};
  end

  initial begin
    int qa[2][$];
    int q1[$], q2[$];
    int qq[$][$];
    bit dict[int];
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
    c = c ? {} : {};
    scalar_arg(c ? {} : {});
    c = dict.exists({});
    dict.delete({});
    qa = $signed({});
    qa = $unsigned({});
    c = 1'({});
  end

  task ref_arg(ref int values[$]);
  endtask

  function void out_func (output int q[$]);
  endfunction

  function void inout_func(inout int q[$]);
  endfunction

  initial begin
    int values[$];
    bit choose;
    ref_arg({});
    out_func({});
    ref_arg(choose ? {} : values);
    out_func(choose ? {} : values);
    out_func(choose ? values : {});
    inout_func({});
    inout_func(choose ? {} : values);
    inout_func(choose ? values : {});
  end
endmodule
