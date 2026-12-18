// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// An always_comb reading a variable that is a copy of one it writes, where
// optimizations replace the read with one of the written variable, still
// follows the value it reads. Each such block reads and writes in a loop that
// is not unrolled, so DFG does not synthesize it, and V3Split does not split it.

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

// verilator lint_off UNOPTFLAT

// DFG replaces the read of 'resolved' with a read of 'driven'. It is copied in
// parts, so it is not a whole variable copy that V3Coalesce would replace first.
module sub_dfg (
    input logic [2:0] data,
    output logic [2:0] result
);
  logic [2:0] driven;
  logic [2:0] resolved;
  always_comb begin
    /* verilator unroll_disable */
    for (int i = 0; i < 3; ++i) begin
      result[i] = resolved[i];
      driven[i] = data[i];
    end
  end
  assign resolved[2:1] = driven[2:1];
  assign resolved[0] = driven[0];
endmodule

// V3Coalesce replaces the read of 'resolved' with a read of 'driven'
module sub_coalesce (
    input logic [2:0] data,
    output logic [2:0] result
);
  logic [2:0] driven;
  logic [2:0] resolved;
  always_comb begin
    /* verilator unroll_disable */
    for (int i = 0; i < 3; ++i) begin
      result[i] = resolved[i];
      driven[i] = data[i];
    end
  end
  assign resolved = driven;
endmodule

// Port aliasing makes 'feedback' and 'driven' the same variable
module sub_port (
    input logic [2:0] data,
    input logic [2:0] feedback,
    output logic [2:0] driven,
    output logic [2:0] result
);
  always_comb begin
    /* verilator unroll_disable */
    for (int i = 0; i < 3; ++i) begin
      result[i] = feedback[i];
      driven[i] = data[i];
    end
  end
endmodule

module sub_port_wrap (
    input logic [2:0] data,
    output logic [2:0] result
);
  wire [2:0] loopback;
  sub_port u_port (
      .data(data),
      .feedback(loopback),
      .driven(loopback),
      .result(result)
  );
endmodule

module t;
  logic clk = 1'b0;
  always #1 clk = ~clk;

  logic [2:0] data = '0;
  always @(posedge clk) data <= data + 3'd1;

  wire [2:0] res_dfg;
  wire [2:0] res_coalesce;
  wire [2:0] res_port;
  sub_dfg u_dfg (
      .data(data),
      .result(res_dfg)
  );
  sub_coalesce u_coalesce (
      .data(data),
      .result(res_coalesce)
  );
  sub_port_wrap u_port_wrap (
      .data(data),
      .result(res_port)
  );

  initial begin
    repeat (8) begin
      @(negedge clk);
      `checkh(res_dfg, data);
      `checkh(res_coalesce, data);
      `checkh(res_port, data);
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
