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
    qa = {{}, {}};
    qa = '{default: {}};
  end
endmodule
