// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 BRDR LIFE
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t;
  // A large struct forced as a whole, an element below it read without a copy of the struct
  typedef struct {
    logic [7:0] mem[10000000];
    logic flag;
  } state_t;
  state_t state;
  state_t source;
  logic [7:0] observed;
  assign source.mem[0] = 8'h2a;
  assign observed = state.mem[0];
  initial begin
    #1;
    force state = source;
    #1;
    `checkh(observed, 8'h2a);
    `checkh(state.mem[0], 8'h2a);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
