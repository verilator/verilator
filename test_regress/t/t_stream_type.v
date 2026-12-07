// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  typedef logic [5:0] six_t;
  typedef enum logic [5:0] {E_STREAM = 6'b011100} enum_t;

  initial begin
    bit b;
    automatic logic [2:0] foo0 [1:0] = '{0, 0};
    automatic logic [2:0] foo2 [1:0] = '{0, 2};
    automatic logic [2:0] foo4 [1:0] = '{1, 0};

    b = |type(logic [5:0])'({>>{foo0}});
    $display("foo0 %p -> %b", foo0, b);
    `checkh(b, 1'b0);

    b = |type(logic [5:0])'({>>{foo2}});
    $display("foo0 %p -> %b", foo2, b);
    `checkh(b, 1'b1);

    b = |type(logic [5:0])'({>>{foo4}});
    $display("foo0 %p -> %b", foo4, b);
    `checkh(b, 1'b1);

    begin
      // A queue streamed in a cast is a bit-stream cast, in any expression
      automatic reg [2:0] que0[$] = '{0, 0};
      automatic reg [2:0] que1[$] = '{3, 4};
      b = |type(logic [$bits(que0[0])*2-1:0])'({>>{que0}});
      `checkh(b, 1'b0);
      b = |type(logic [5:0])'({>>{que1}});
      `checkh(b, 1'b1);
      `checkh(type(logic [5:0])'({>>{que1}}) + 6'd1, 6'b011101);
      `checkh(type(logic [5:0])'({<<{que1}}), 6'b001110);
      `checkh(type(logic [5:0])'({<<3{que1}}), 6'b100011);
      `checkh(six_t'({>>{que1}}) + 6'd1, 6'b011101);
      `checkh(enum_t'({>>{que1}}), E_STREAM);
    end

    begin
      // A queue streamed in a cast to a signed type
      automatic byte bytes[$] = '{8'hf0, 8'h12, 8'h34, 8'h56};
      `checkh(int'({>>{bytes}}) < 0, 1'b1);
      `checkh(int'({<<8{bytes}}) < 0, 1'b0);
    end

    begin
      // A wide queue streamed in a cast
      automatic reg [49:0] wide[$] = '{3, 4};
      `checkh(type(logic [99:0])'({>>{wide}}), 100'hc000000000004);
      `checkh(type(logic [99:0])'({<<{wide}}), 100'h2000000000003000000000000);
    end

    begin
      // A dynamic array streamed in a cast is a bit-stream cast, in any expression
      automatic reg [2:0] dyn0[] = new[2];
      automatic reg [2:0] dyn1[] = new[2];
      dyn1[0] = 3;
      dyn1[1] = 4;
      b = |type(logic [5:0])'({>>{dyn0}});
      `checkh(b, 1'b0);
      b = |type(logic [5:0])'({>>{dyn1}});
      `checkh(b, 1'b1);
      `checkh(type(logic [5:0])'({>>{dyn1}}) + 6'd1, 6'b011101);
      `checkh(type(logic [5:0])'({<<{dyn1}}), 6'b001110);
      `checkh(type(logic [5:0])'({<<3{dyn1}}), 6'b100011);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
