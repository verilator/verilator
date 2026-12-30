// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module whole (
    inout wire [6:0] a,
    inout wire [6:0] b
);
  alias a = b;
endmodule

module part (
    inout wire [6:0] a,
    inout wire [2:0] b
);
  alias a[4:2] = b;
endmodule

module t (
    input clk
);
  int cyc = 0;

  wire [6:0] whole_a = 7'(cyc * 13);
  wire [6:0] whole_b;
  whole u_whole (
      .a(whole_a),
      .b(whole_b)
  );

  wire [6:0] part_a = 7'(cyc * 13);
  wire [2:0] part_b;
  part u_part (
      .a(part_a),
      .b(part_b)
  );

  wire [2:0] x = 3'(cyc);
  wire [3:0] y = 4'(cyc * 3);
  wire [6:0] z;
  alias z = {x, y};

  always @(posedge clk) begin
    cyc <= cyc + 1;
    if (cyc == 5) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
