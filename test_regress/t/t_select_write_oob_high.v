// DESCRIPTION: Check that a blocking partial write with select outside of MSB
// of a 2-state vector doesn't corrup lvalue write refs.
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv, expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d: $time=%0t got='h%x exp='h%x\n", `__FILE__,`__LINE__, $time, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

module wide_write #(parameter int BITS = 96, WIDTH = 32) ();
  localparam bit [WIDTH-1:0] VALUE = WIDTH'(96'ha55a5aa5_fedcba98_87654321);
  bit [BITS-1:0] words[3];

  task check;
    bit [BITS-1:0] expected;
    for (int offset = 0; offset <= BITS + 1; ++offset) begin
      int word;
      word = offset & 1;
      foreach (words[i]) words[i] = '1;
      words[word][offset+:WIDTH] = VALUE;
      expected = '1;
      for (int bitno = 0; bitno < WIDTH && offset + bitno < BITS; ++bitno) begin
        expected[offset + bitno] = VALUE[bitno];
      end
      `checkh(words[word], expected);
      `checkh(words[word + 1], BITS'('1));
    end
  endtask
endmodule

module t;
  for (genvar i = 0; i < 2; ++i) begin : gen_width
    localparam int BITS = i == 0 ? 96 : 101;
    wide_write #(BITS, 32) w32 ();
    wide_write #(BITS, 64) w64 ();
    wide_write #(BITS, 95) w95 ();
  end

  initial begin
    bit [5:0] x;
    integer i;

    // verilator lint_off SELRANGE
    x = 'h0;
    x[8:4] = 5'b10001;
    `checkh(x, 6'b010000);  // Const, partially OOB high

    x = 'h0;
    x[11:6] = 6'b111111;
    `checkh(x, '0);  // Const, fully OOB high

    x = 'h0;
    x[9:3] = 7'b1011010;
    `checkh(x, 6'b010000);  // Const, select width > declared width, OOB high

    // verilator lint_off WIDTHTRUNC
    x = '1;
    x[48'h1_0000_0000] = 1'b0;
    `checkh(x, '1);
    `checkh(x[48'h1_0000_0000], 1'b0);
    // verilator lint_on WIDTHTRUNC

    i = 4;
    x = 'h0;
    x[i+:5] = 5'b10001;
    `checkh(x, 6'b010000);  // Var, partially OOB high

    i = 6;
    x = 'h0;
    x[i+:6] = 6'b111111;
    `checkh(x, '0);  // Var, fully OOB high

    i = 3;
    x = 'h0;
    x[i+:7] = 7'b1011010;
    `checkh(x, 6'b010000);  // Var, select width > declared width, OOB high
    // verilator lint_on SELRANGE

    gen_width[0].w32.check();
    gen_width[0].w64.check();
    gen_width[0].w95.check();
    gen_width[1].w32.check();
    gen_width[1].w64.check();
    gen_width[1].w95.check();
    $write("*-* All finished *-*\n");
    $finish;
  end
endmodule
