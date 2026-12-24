// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// 'super.' and 'this.' name only class members, so must not find 't.missing'
module t;
  function automatic int missing();
    return 1;
  endfunction

  class Base;
  endclass

  class Derived extends Base;
    function int from_super();
      return super.missing();
    endfunction

    function int from_this();
      return this.missing();
    endfunction
  endclass
endmodule
