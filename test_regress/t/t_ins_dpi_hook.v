// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Two instances of one hierarchy, hooked at different levels: inside the first (a1.b1.out)
// and at the output port of the second (a2.out). The faults are active from time zero, and
// again in a phase where the inputs are not changing (so only the trigger re-evaluates the hooks).

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module module_b (
    input logic [7:0] in1,
    input logic [7:0] in2,
    output logic [7:0] out
);
  always_comb out = in1 + in2;
endmodule

module module_a (
    input logic [7:0] in1,
    input logic [7:0] in2,
    output logic [7:0] out
);
  module_b b1 (
      .in1(in1),
      .in2(in2),
      .out(out)
  );
endmodule

module t;
  logic [7:0] in1a, in2a, in1b, in2b;
  logic [7:0] outa, outb;

  module_a a1 (
      .in1(in1a),
      .in2(in2a),
      .out(outa)
  );
  module_a a2 (
      .in1(in1b),
      .in2(in2b),
      .out(outb)
  );

  function automatic bit active();
    return $time < 5 || ($time >= 30 && $time < 40);
  endfunction

  initial begin
    for (int i = 0; i < 60; ++i) begin
      if (i < 20 || i >= 50) begin
        in1a = 8'(i);
        in2a = 8'(3 * i);
        in1b = 8'(i + 7);
        in2b = 8'(5 * i);
      end
      #1;
      `checkh(outa, (in1a + in2a) ^ (active() ? 8'h5a : 8'h0));
      `checkh(a1.b1.out, (in1a + in2a) ^ (active() ? 8'h5a : 8'h0));
      `checkh(outb, (in1b + in2b) ^ (active() ? 8'h3c : 8'h0));
      `checkh(a2.b1.out, in1b + in2b);
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
