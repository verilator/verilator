// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2027 Joel Obinna-Eze
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t;
  bit clk;
  bit sel;
  logic [15:0] data;
  logic [15:0] shared_v;
  logic [15:0] result;
  logic [15:0] sampled;
  logic [15:0] sink;
  logic [15:0] source;
  logic [15:0] observed;

  function automatic logic [15:0] fetch(input int depth);
    if (depth > 0) return fetch(depth - 1);
    return source;
  endfunction

  always_comb observed = fetch(2);

  function automatic logic [15:0] read_back(input int depth);
    if (depth > 0) return read_back(depth - 1);
    return shared_v;
  endfunction

  function automatic logic [15:0] store(input int depth, input logic [15:0] value);
    if (depth > 0) return store(depth - 1, value);
    shared_v = value;
    return read_back(1) + 1;
  endfunction

  // The reader must see the write made by the recursive call in the same time step.
  always_comb begin
    logic [15:0] tmp;
    tmp = shared_v + 16'h0100;
    if (sel) tmp = tmp ^ 16'h00ff;
    result = tmp;
  end
  always_comb sink = store(1, data ^ 16'h5a5a);
  always_ff @(posedge clk) sampled <= result;

  initial begin
    #1 data = 16'h1234;
    #1 clk = 1;
    #1;
    `checkh(shared_v, 16'h486e);
    `checkh(sink, 16'h486f);
    `checkh(result, 16'h496e);
    `checkh(sampled, 16'h496e);
    source = 16'habcd;
    #1;
    `checkh(observed, 16'habcd);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
