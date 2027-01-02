// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkb(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='b%x exp='b%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define IMPURE_ONE |($random | $random)
// verilog_format: on

class source;
  int x;
  function int get();
    return x;
  endfunction
endclass

module t;
  source obj = new;
  source other = new;
  int value;

  initial begin
    obj.x = 1;
    assign value = obj.get();
    `checkb(value, 1)
    obj.x = 2;
    `checkb(value, 2)
    other.x = 3;
    obj = other;
    `checkb(value, 3)
    deassign value;
  end

  reg [1:0] a = 0, b = 1;
  reg [1:0] r;

  logic [7:0] raw = 8'hA5;
  logic [7:0] fa  /* verilator forceable */;
  assign fa = raw;
  logic fb;
  logic fc  /* verilator forceable */;

  initial begin
    r = 2'b00;
    assign r = 2'b01;
    `checkb(r, 2'b01)
    r = 2'b00;  // ignored
    #1;
    `checkb(r, 2'b01)
    deassign r;
    `checkb(r, 2'b01)
    r = 2'b00;
    `checkb(r, 2'b00)
    assign r = a;
    `checkb(r, 2'b00)
    a = 2'b01;
    `checkb(r, 2'b01)
    a = 2'b00;
    `checkb(r, 2'b00)
    force r = a + b;
    a = 2'b00;
    b = 2'b00;
    #1;
    `checkb(r, 2'b00)
    a = 2'b01;
    b = 2'b01;
    #1;
    `checkb(r, 2'b10)
    assign r = b;  // covered
    r = 2'b11;  // ignored
    `checkb(r, 2'b10)
    release r;
    `checkb(r, 2'b01)
    b = 2'b00;
    `checkb(r, 2'b00)

    for (int i = 0; i < 20; ++i) begin
      raw = 8'h11 + i[7:0];
      `checkb(fa, raw)
    end
    raw = 8'hA5;

    if (`IMPURE_ONE == 0) force fa = 8'h00;
    else release fa;
    assign fb = 1'b1;
    `checkb(fa, 8'hA5);
    `checkb(fb, 1'b1);

    assign fc = 1'b1;
    #1 deassign fc;
    #1;
    fc <= 1'b0;
    #1;
    `checkb(fc, 1'b0);

    $finish;
  end
endmodule
