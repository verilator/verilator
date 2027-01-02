// DESCRIPTION: Verilator: Verify that implicit-default and explicit-equivalent
// class type parameters resolve to the same specialization.
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

// verilog_format: off
`define stop $stop
`define checkt(exp, result) \
  do \
    if ($typename(exp) !== $typename(result)) begin \
      $write("%s !== %s\n", $typename(exp), $typename(result)); \
      `stop; \
    end \
  while(0)
// verilog_format: on

package p;
  class W #(
      type T = int
  );
    T v;
  endclass

  class Holder #(
      type U = W#()
  );
    U u;
  endclass

  typedef Holder#() H_imp_t;  // implicit default
  typedef Holder#(W#(int)) H_exp_t;  // explicit equivalent default
endpackage

class Sample #(type DATA_T = bit [3:0]);
endclass

class Agent #(type DATA_T = bit [4:0],
              type IF_T = Sample #(.DATA_T(DATA_T)));
  typedef IF_T if_t;
endclass

interface SampleIf #(type DATA_T = bit [3:0]);
endinterface

class AgentIf #(type DATA_T = bit [4:0],
                type IF_T = virtual SampleIf #(.DATA_T(DATA_T)));
  typedef IF_T if_t;
endclass

module t;
  p::H_imp_t imp;
  p::H_exp_t exp;
  Agent#()::if_t sample_5_1;
  Sample#(bit [4:0]) sample_5_2;
  Agent#(bit [6:0])::if_t sample_7_1;
  Sample#(bit [6:0]) sample_7_2;

  AgentIf#()::if_t sample_if_5_1;
  virtual SampleIf#(bit [4:0]) sample_if_5_2;
  AgentIf#(bit [6:0])::if_t sample_if_7_1;
  virtual SampleIf#(bit [6:0]) sample_if_7_2;

  initial begin
    imp = new;
    sample_5_1 = new;
    sample_7_1 = new;

    `checkt(exp, imp);
    `checkt(sample_5_2, sample_5_1);
    `checkt(sample_7_2, sample_7_1);
    `checkt(sample_if_5_2, sample_if_5_1);
    `checkt(sample_if_7_2, sample_if_7_1);

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
