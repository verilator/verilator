// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

package dumppkg;

  typedef struct packed {logic [1:0] f;} str_t;

  class parameterized #(
      type T
  );
  endclass

  class base;
    rand int m_a;
    int m_plain;
    str_t m_s;
    parameterized #(int) m_params;
    constraint c_a {
      m_a > 0;
      m_a < 100;
    }
    static constraint c_static {m_a != 7;}

    // Overridden on the consumer side
    virtual function int get();
      return 1;
    endfunction

    function void plain();
      m_plain = 1;
    endfunction

    static function int stat();
      return 2;
    endfunction
  endclass

  class holder;
    base m_b;
    function new();
      m_b = new;
    endfunction
  endclass

endpackage
