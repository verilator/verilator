// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eduardo Schwarz Danni
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t (
    output logic [7:0] out_port
);
  logic clk = 0;
  always #5 clk = ~clk;

  int cyc = 0;
  logic [127:0] wide = 0;
  logic [7:0] arr_a[0:3];
  logic [7:0] arr_b[0:3];
  logic [7:0] lut;
  logic [31:0] lut_sum = 0;
  real rt = 0.0;
  logic [127:0] konst = 0;
  logic [511:0] konst512 = 0;
  int local_sum = 0;

  always_comb begin
    case (cyc[3:0])
      4'd0: lut = 8'h3a;
      4'd1: lut = 8'h91;
      4'd2: lut = 8'h07;
      4'd3: lut = 8'hc4;
      4'd4: lut = 8'h5e;
      4'd5: lut = 8'h22;
      4'd6: lut = 8'hf0;
      4'd7: lut = 8'h18;
      4'd8: lut = 8'h6b;
      4'd9: lut = 8'had;
      4'd10: lut = 8'h33;
      4'd11: lut = 8'h7c;
      4'd12: lut = 8'he9;
      4'd13: lut = 8'h40;
      4'd14: lut = 8'h95;
      default: lut = 8'h01;
    endcase
  end

  always @(posedge clk) begin
    cyc <= cyc + 1;
    wide <= {wide[126:0], wide[127]} ^ 128'h0123456789abcdef_fedcba9876543210;
    arr_a[cyc[1:0]] <= cyc[7:0];
    arr_b <= arr_a;
    lut_sum <= lut_sum + {24'h0, lut};
    rt = $realtime;
    konst = 128'h0f1e2d3c4b5a6978_8796a5b4c3d2e1f0;
    konst512 = {128'h0123456789abcdef_0011223344556677, 128'h8899aabbccddeeff_7766554433221100,
                128'hdeadbeefcafef00d_0badc0de12345678, 128'h1357924680aceb0f_fedcba9876543210};
    begin : b_local
      automatic int step = 3;
      step = step + cyc;
      local_sum <= local_sum + step;
    end
    if (cyc == 20) begin
      $display("wide=%x lut_sum=%0d rt=%0g out=%0d", wide, lut_sum, rt, out_port);
      `checkh(wide, 128'hcd36b54932cc1fe3cd36b54932cc1fe3);
      `checkd(lut_sum, 2106);
      `checkd(arr_b[0], 16);
      `checkd(arr_b[1], 17);
      `checkd(arr_b[2], 18);
      `checkd(arr_b[3], 15);
      `checkd(out_port, 8'd20);
      if (rt != 205.0) `stop;
      `checkh(konst, 128'h0f1e2d3c4b5a6978_8796a5b4c3d2e1f0);
      `checkh(konst512[511:448], 64'h0123456789abcdef);
      `checkh(konst512[63:0], 64'hfedcba9876543210);
      `checkd(local_sum, 250);
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end

  assign out_port = cyc[7:0];
endmodule
