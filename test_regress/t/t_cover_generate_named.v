// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Antmicro
// SPDX-License-Identifier: CC0-1.0

module cover_check (
  input logic clk,
  input logic [3:0] data
);
  // A total of 51 coverage records should be reported

  // 4 instances
  genvar i;
  generate
    for (i = 0; i < 4; i++) begin
      cp : cover property (@(posedge clk) data[i] == 1'b1);
    end
  endgenerate

  // 8 instances
  for (genvar j = 0; j < 4; j++) begin
    begin : a
      begin : b
        cp : cover property (@(posedge clk) data[0] == 1'b0);
      end
    end

    begin : b
      cp : cover property (@(posedge clk) data[0] == 1'b1);
    end
  end

  // 16 instances
  for (genvar k = 0; k < 4; k++) begin : block1
    for (genvar l = 0; l < 4; l++) begin : block2
      cp : cover property (@(posedge clk) data[l] == 1'b0);
    end
  end

  // 16 instances
  for (genvar m = 0; m < 4; m++) begin : block2
    for (genvar n = 0; n < 4; n++) begin : block1
      cp : cover property (@(posedge clk) data[n] == 1'b1);
    end
  end

  // 2 instances
  begin : b
    cover property (@(posedge clk) data[0] == 1'b1);
    cover property (@(posedge clk) data[1] == 1'b1);
  end

  // 2 instances
  begin
    cover property (@(posedge clk) data[2] == 1'b0);
    cover property (@(posedge clk) data[3] == 1'b1);
  end

  // 2 instances
  cover property (@(posedge clk) data[0] == 1'b0);
  cover property (@(posedge clk) data[1] == 1'b0);

  // 1 instance
  begin : a
    begin : b
      cover property (@(posedge clk) data[0] == 1'b0);
    end
  end
endmodule

module t;
  logic clk = 0;
  logic [3:0] data = 0;

  always #5 clk = ~clk;

  cover_check a (.*);
  cover_check b (.*);

  initial begin
    for (int i = 0; i < 5; i++) begin
      @(negedge clk);
      data += 1'b1;
    end
    $finish;
  end
endmodule
