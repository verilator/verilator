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
  logic clk = 0;
  always #1 clk = ~clk;

  // Several processes awaiting the same event share one trigger scheduler
  int cnt1 = 0;
  int cnt2 = 0;
  time time3 = 0;
  initial forever begin
    @(posedge clk);
    ++cnt1;
  end
  initial forever begin
    @(posedge clk);
    @(posedge clk);
    ++cnt2;
  end
  initial begin
    repeat (5) @(posedge clk);
    time3 = $time;
  end

  // Awaiting the opposite edge must not consume a pending static process trigger.
  bit rising_clk = 0;
  int rising_count = 0;
  always @(posedge rising_clk) ++rising_count;
  initial begin
    #1 rising_clk = 1;
    @(negedge rising_clk);
  end

  bit falling_clk = 1;
  int falling_count = 0;
  always @(negedge falling_clk) ++falling_count;
  initial begin
    #1 falling_clk = 0;
    @(posedge falling_clk);
  end

  bit changed_clk = 0;
  int changed_count = 0;
  always @(changed_clk) ++changed_count;
  initial begin
    #1 changed_clk = 1;
    @(negedge changed_clk);
  end

  // Same, when the awaited edge also drives another clock and a nonblocking assignment
  bit gen_src_clk = 0;
  bit gen_clk = 0;
  bit gen_q = 0;
  int gen_count = 0;
  int gen_src_count = 0;
  always @(negedge gen_src_clk) begin
    gen_clk = ~gen_clk;
    if (gen_clk) gen_q <= ~gen_q;
  end
  always @(posedge gen_clk) ++gen_count;
  always @(posedge gen_src_clk) ++gen_src_count;
  initial begin
    #1 gen_src_clk = 1;
    @(negedge gen_src_clk);
  end

  initial begin
    #40;
    `checkd(cnt1, 20);
    `checkd(cnt2, 10);
    `checkd(time3, 9);
    `checkd(rising_count, 1);
    `checkd(falling_count, 1);
    `checkd(changed_count, 1);
    `checkd(gen_count, 0);
    `checkd(gen_src_count, 1);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
