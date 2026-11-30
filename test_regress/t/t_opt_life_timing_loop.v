// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2025 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%t %%Error: %s:%0d:  got=%0d exp=%0d\n", $time, `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;

  bit clk = 0;
  always #10 clk = ~clk;

  // Case A
  bit [3:0] cnt_A = 0;
  task task_A();
    $display("[%0t] %m enter", $time);
    cnt_A = 0;
    repeat (2) @(posedge clk);
    for (int i = 0; i < 8; i++) begin : loop
      $display("[%0t] %m inc %0d", $time, i);
      ++cnt_A;
      repeat (2) @(posedge clk);
    end
    $display("[%0t] %m inc final", $time);
    ++cnt_A;
    repeat (2) @(posedge clk);
    $display("[%0t] %m exit", $time);
  endtask

  // Case B - Same, with 'repeat' unrolled
  bit [3:0] cnt_B = 0;
  task task_B();
    $display("[%0t] %m enter", $time);
    cnt_B = 0;
    @(posedge clk);
    @(posedge clk);
    for (int i = 0; i < 8; i++) begin : loop
      ++cnt_B;
      @(posedge clk);
      @(posedge clk);
    end
    $display("[%0t] %m inc final", $time);
    ++cnt_B;
    @(posedge clk);
    @(posedge clk);
    $display("[%0t] %m exit", $time);
  endtask

  // Assignment before an if/else must survive when a branch suspends
  // in a loop calling a non-inlined task (#9398)
  logic cond_C = 1'b1;
  int cnt_C = 0;
  logic [7:0] y_C = 8'h11;
  logic [7:0] obs_C = 8'h00;

  task automatic wait_C(input int d);
    if (d > 0) wait_C(d - 1);
    else #5;
  endtask

  initial begin
    y_C = 8'hAA;
    if (cond_C) begin
      while (cnt_C < 1) begin
        cnt_C = cnt_C + 1;
        wait_C(0);
      end
      y_C = 8'h22;
    end else begin
      y_C = 8'h33;
    end
  end

  initial begin
    #2 obs_C = y_C;
    #6 cond_C = 1'b0;
    `checkd(obs_C, 8'hAA);
    `checkd(y_C, 8'h22);
  end

  // Same as above, with the suspending loop in the else branch
  logic cond_D = 1'b0;
  int cnt_D = 0;
  logic [7:0] y_D = 8'h11;
  logic [7:0] obs_D = 8'h00;

  initial begin
    y_D = 8'hAA;
    if (cond_D) begin
      y_D = 8'h33;
    end else begin
      while (cnt_D < 1) begin
        cnt_D = cnt_D + 1;
        wait_C(0);
      end
      y_D = 8'h22;
    end
  end

  initial begin
    #2 obs_D = y_D;
    #6 `checkd(obs_D, 8'hAA);
    `checkd(y_D, 8'h22);
  end

  // Same as above, with a timing control directly in the branch
  logic cond_E = 1'b1;
  logic [7:0] y_E = 8'h11;
  logic [7:0] obs_E = 8'h00;

  initial begin
    y_E = 8'hAA;
    if (cond_E) begin
      #5;
      y_E = 8'h22;
    end else begin
      y_E = 8'h33;
    end
  end

  initial begin
    #2 obs_E = y_E;
    #6 `checkd(obs_E, 8'hAA);
    `checkd(y_E, 8'h22);
  end

  initial begin
    task_A();
    $display("[%0t] taks_A return 1", $time);
    task_A();
    $display("[%0t] taks_A return 2", $time);
  end

  initial begin
    task_B();
    $display("[%0t] taks_B return 1", $time);
    task_B();
    $display("[%0t] taks_B return 2", $time);

    #100;
    $write("*-* All Finished *-*\n");
    $finish;
  end

  always_ff @(posedge clk) begin
    #1 `checkd(cnt_A, cnt_B);
  end

endmodule
