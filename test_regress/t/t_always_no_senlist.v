// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0)
// verilog_format: on

// An 'always' without a sensitivity list is not combinational logic

class Ticker;
  task tick();
    #2;
  endtask
endclass

module t;
  Ticker ticker = new;

  // Waits only in a called method, so has no timing control of its own, but still repeats on
  // it. Swaps 'x' and 'y' on every tick, which needs both nonblocking assignments to read the
  // values before the tick.
  logic x = 0;
  logic y = 1;
  always begin
    ticker.tick();
    x <= y;
    y <= x;
  end
  initial begin
    #1;
    for (int i = 0; i < 4; ++i) begin
      `checkh({x, y}, i[0] ? 2'b10 : 2'b01);
      #2;
    end
  end

  // An 'always @*' with a timing control, directly or in a called method, is not
  // combinational logic, so keeps its nonblocking assignment
  logic star_d = 0;
  logic star_direct = 0;
  logic star_call = 0;
  // verilator lint_off ALWNOWAIT
  always @* begin
    #2;
    star_direct <= star_d;
  end
  always @* begin
    ticker.tick();
    star_call <= star_d;
  end
  // verilator lint_on ALWNOWAIT
  initial begin
    for (int i = 0; i < 4; ++i) begin
      #1 star_d = ~star_d;
      #4 `checkh(star_direct, star_d);
      `checkh(star_call, star_d);
    end
  end

  // An always_ff whose event control is not first in its body loops on it, so behaves like
  // a flop on the same clock
  logic clk = 0;
  always #1 clk = ~clk;
  logic ff_d = 0;
  logic ff_q;
  always_ff begin
    ff_q <= ff_d;
    @(posedge clk);
  end
  logic ff_exp = 0;
  always_ff @(posedge clk) ff_exp <= ff_d;
  always @(negedge clk) begin
    `checkh(ff_q, ff_exp);
    ff_d <= ~ff_d;
  end

  initial begin
    #21;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
