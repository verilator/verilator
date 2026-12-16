// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2022 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

class Cls;
  rand real r;
  constraint c {r dist {[0.0 : $] :/ 1};}
endclass

module t;
  initial begin
    if ($) $stop;
    begin
      int x;
      if (x inside {[1 : 2], $}) $stop;
    end
  end
endmodule
