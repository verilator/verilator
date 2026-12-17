// DESCRIPTION: Verilator: Verilog Test module
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2022 Todd Strader
// SPDX-License-Identifier: CC0-1.0

module wide_unpack_assign (
    input wire [94:0] src[2]  /* verilator public_flat_rw */,
    output wire [94:0] dst[2]  /* verilator public_flat_rw */
);
  /* verilator no_inline_module */
  assign dst = src;
endmodule

module sub (
    output logic [31:0] sub_s1up_out[0:0]  /* verilator public_flat_rw */,
    input logic sub_clk,
    input logic [31:0] sub_s1up_in[0:0]  /* verilator public_flat_rw */
);

  // Evaluate clock edges
  always @(posedge sub_clk) begin
    sub_s1up_out <= sub_s1up_in;
  end

endmodule


module t (
    input clk
);

  integer cyc = 0;
  logic [31:0] s1up_in[1];
  logic [31:0] s1up_out[1];
  logic [94:0] wide_unpack[2];
  wire [94:0] wide_unpack_copy[2];

  sub the_sub (
      .sub_s1up_in(s1up_in),
      .sub_s1up_out(s1up_out),
      .sub_clk(clk)
  );

  wide_unpack_assign wide_unpack_assign_i (
      .src(wide_unpack),
      .dst(wide_unpack_copy)
  );

  initial begin
    wide_unpack[0] = 95'h1_0000_0000_0000_0000;
    wide_unpack[1] = 95'h1234_5678_9abc_def0_1357_2468;
  end

  always_comb s1up_in[0] = cyc;

  always @(posedge clk) begin
    cyc <= cyc + 1;

    if (cyc == 10) begin
      if (s1up_out[0] != 9) begin
        $display("%%Error: got %0d instead of 9", s1up_out[0]);
        $stop;
      end
      if (the_sub.sub_s1up_in[0] != 10) begin
        $display("%%Error: the_sub.sub_s1up_in was %0d instead of 10", the_sub.sub_s1up_in[0]);
        $stop;
      end
      if (wide_unpack_copy[0] != 95'h1_0000_0000_0000_0000) begin
        $display("%%Error: wide_unpack_copy[0] was %x", wide_unpack_copy[0]);
        $stop;
      end
      if (wide_unpack_copy[1] != 95'h1234_5678_9abc_def0_1357_2468) begin
        $display("%%Error: wide_unpack_copy[1] was %x", wide_unpack_copy[1]);
        $stop;
      end
      $display("final cycle = %0d", cyc);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

endmodule
