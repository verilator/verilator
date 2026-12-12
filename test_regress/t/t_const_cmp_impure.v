// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;

  int cnt = 0;
  function automatic logic [7:0] f();
    ++cnt;
    return 8'd3;
  endfunction

  // Comparisons that are constant due to unsigned arithmetic or limited range,
  // but have an operand with side effects that must still be evaluated
  initial begin
    logic r;
    // UNSIGNED
    r = f() < 8'd0;
    `checkd(r, 1'b0);
    `checkd(cnt, 1);
    r = f() >= 8'd0;
    `checkd(r, 1'b1);
    `checkd(cnt, 2);
    r = 8'd0 > f();
    `checkd(r, 1'b0);
    `checkd(cnt, 3);
    r = 8'd0 <= f();
    `checkd(r, 1'b1);
    `checkd(cnt, 4);
    // CMPCONST
    r = f() > 8'hff;
    `checkd(r, 1'b0);
    `checkd(cnt, 5);
    r = f() <= 8'hff;
    `checkd(r, 1'b1);
    `checkd(cnt, 6);
    r = 8'hff < f();
    `checkd(r, 1'b0);
    `checkd(cnt, 7);
    r = 8'hff >= f();
    `checkd(r, 1'b1);
    `checkd(cnt, 8);
    begin
      bit [3:0] q[$];
      bit [3:0] b;
      bit [1:0] hits;
      q = '{4'd3, 4'd3};
      r = |(8'h80 ^ 8'(q.pop_front()));
      `checkd(r, 1'b1);
      `checkd(q.size(), 1);
      r = 8'h80 != 8'(q.pop_front());
      `checkd(r, 1'b1);
      `checkd(q.size(), 0);
      q = '{4'd0, 4'd1};
      for (int i = 0; i < 2; ++i) begin
        b = q.pop_front();
        hits[1] = |(8'bx000_0000 ^ 8'(b));
        hits[0] = 8'bx000_0000 != 8'(b);
        `checkd(hits, i == 0 ? 2'b00 : 2'b11);
        hits[1] = 8'b1000_000z == 8'(b);
        hits[0] = 8'b1000_000z != 8'(b);
        `checkd(hits, 2'b01);
      end
    end

    begin
      bit [7:0] q[$];
      logic [7:0] masked;
      localparam bit MASK_X_OK = pick(2'b10, 4'b0001) === 1'b1;
      q = '{8'h11};
      masked = 8'h0f & (8'h03 ^ ((q.pop_front() << 4) | 8'h01));
      `checkd(masked, 8'h02);
      `checkd(q.size(), 0);
      `checkd(MASK_X_OK, 1'b1);
    end

    $write("*-* All Finished *-*\n");
    $finish;
  end
  function automatic logic pick(input logic [1:0] a, input logic [3:0] v);
    return v[((a ^ 2'b10) & 2'bx1) +: 1];
  endfunction
endmodule
