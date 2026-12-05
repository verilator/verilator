// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 BRDR LIFE
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module t (
    input wire clk,
    output reg [31:0] cyc
);
  initial cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;

  // Struct with an array member, forced as a whole from C++ in cycles 3 to 8, and an element
  // released in the meantime
  typedef struct {
    logic [6:0] arr[3:2];
    logic flag;
  } st_t;
  st_t s  /*verilator forceable*/;
  logic [6:0] q;
  int i;
  assign q = s.arr[3];
  initial begin
    s.arr[2] = 7'h11;
    s.arr[3] = 7'h22;
    s.flag = 1'b1;
    i = 2;
  end

  always @(posedge clk) begin
    case (cyc)
      1: begin
        `checkh(q, 7'h22);
        `checkh(s.arr[3], 7'h22);
        `checkh(s.arr[i], 7'h11);
        `checkh(s.flag, 1'b1);
      end
      4: begin
        `checkh(q, 7'h44);
        `checkh(s.arr[3], 7'h44);
        `checkh(s.arr[i], 7'h33);
        `checkh(s.flag, 1'b0);
        release s.arr[3];
      end
      6: begin
        `checkh(q, 7'h44);
        `checkh(s.arr[3], 7'h44);
        `checkh(s.arr[i], 7'h33);
        `checkh(s.flag, 1'b0);
      end
      10: begin
        `checkh(s.arr[i], 7'h11);
        `checkh(s.flag, 1'b1);
        $write("*-* All Finished *-*\n");
        $finish;
      end
      default: ;
    endcase
  end
endmodule
