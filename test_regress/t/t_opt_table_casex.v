// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv, expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__, `__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  reg [5:0] cond;
  reg [2:1] expr;
  integer result;

  // verilator lint_off CASEX
  always @(cond or expr) begin
    casex (cond)
      6'b01_??10: result = 1;
      {2'b10, 4'b??10}: result = 2;
      {expr[1], 1'bx, 4'b??01}: result = 3;
      6'bxxxxxx: result = 4;
    endcase
  end
  // verilator lint_on CASEX

  logic [3:0] c4;
  logic [1:0] e2;
  int r_casex;
  int r_casez;
  int r_case;

  // verilator lint_off CASEWITHX
  // verilator lint_off CASEX
  always_comb begin
    r_casex = 0;
    r_casez = 0;
    r_case = 0;
    casex (c4)
      {e2[0], 1'b0, e2[0], 1'bx}: r_casex = 1;
      default: r_casex = 2;
    endcase
    casez (c4)
      {e2[0], 2'b0?, 1'bx}: r_casez = 1;
      default: r_casez = 2;
    endcase
    case (c4)
      {e2[0], 2'b0?, 1'bx}: r_case = 1;
      default: r_case = 2;
    endcase
  end
  // verilator lint_on CASEX
  // verilator lint_on CASEWITHX

  initial begin
    for (int c = 0; c < 16; ++c) begin
      for (int e = 0; e < 4; ++e) begin
        c4 = 4'(c);
        e2 = 2'(e);
        #1;
        `checkd(r_casex, (c[3] == e[0] && !c[2] && c[1] == e[0]) ? 1 : 2);
        `checkd(r_casez, 2);
        `checkd(r_case, 2);
      end
    end
    for (int c = 0; c < 64; ++c) begin
      for (int e = 0; e < 4; ++e) begin
        cond = 6'(c);
        expr = 2'(e);
        #1;
        if (c[5:4] == 2'b01 && c[1:0] == 2'b10) begin
          `checkd(result, 1);
        end
        else if (c[5:4] == 2'b10 && c[1:0] == 2'b10) begin
          `checkd(result, 2);
        end
        else if (c[5] == e[0] && c[1:0] == 2'b01) begin
          `checkd(result, 3);
        end
        else begin
          `checkd(result, 4);
        end
      end
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
