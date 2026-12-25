// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2011 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

interface bound_if;
endinterface

module bound_class;
  class Cls;
  endclass
endmodule

module t (
    input i
);
  // verilator lint_off MODMISSING
  foobar sub (i);
  bind foobar bound_if i_bound ();
  bind foobar bound_class i_bound_class ();
endmodule
