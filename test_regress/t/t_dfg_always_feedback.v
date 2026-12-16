// DESCRIPTION: Verilator: Verilog test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Guangyuan Xu
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: got=%0x exp=%0x (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0)
// verilog_format: on

module comb_feedback #(
    parameter bit Unroll = 1'b1,
    parameter bit Latch = 1'b0
) (
    input logic [2:0] data,
    output logic [2:0] result
);
  // verilator lint_off UNOPTFLAT
  logic [2:0] driven;
  // verilator lint_on UNOPTFLAT

  task automatic update(input logic [2:0] stimulus, feedback, output logic [2:0] next_driven,
                        sampled);
    /* verilator no_inline_task */
    next_driven = stimulus;
    sampled = feedback;
  endtask

  if (Latch) begin : gen_latch
    // A continuous-assignment chain must not fold the feedback read into a read of driven.
    wire [2:0] link = driven ^ 3'b101;
    wire [2:0] resolved = link ^ 3'b101;
    always_latch if (data[0]) update(data, resolved, driven, result);
  end
  else begin : gen_comb
    // verilator lint_off UNOPTFLAT
    logic resolved[3];
    // verilator lint_on UNOPTFLAT

    always_comb update(data, {resolved[2], resolved[1], resolved[0]}, driven, result);

    if (Unroll) begin : gen_unroll
      always_comb begin
        for (int i = 0; i < 3; ++i) resolved[i] = driven[i];
      end
    end
    else begin : gen_no_unroll
      always_comb begin
        /* verilator unroll_disable */
        for (int i = 0; i < 3; ++i) resolved[i] = driven[i];
      end
    end
  end
endmodule

module t;
  logic clk = 1'b0;
  logic [2:0] data = '0;
  wire [2:0] unrolled, rolled, latched;
  comb_feedback #(
      .Unroll(1'b1)
  ) unroll_dut (
      .data(data),
      .result(unrolled)
  );
  comb_feedback #(
      .Unroll(1'b0)
  ) no_unroll_dut (
      .data(data),
      .result(rolled)
  );
  comb_feedback #(
      .Latch(1'b1)
  ) latch_dut (
      .data(data),
      .result(latched)
  );

  always #1 clk = ~clk;
  always @(posedge clk) data <= data + 3'd1;

  initial begin
    logic [2:0] expected_latched;
    expected_latched = '0;
    repeat (8) begin
      @(negedge clk);
      `checkh(rolled, data);
      `checkh(unrolled, rolled);
      if (data[0]) expected_latched = data;
      `checkh(latched, expected_latched);
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
