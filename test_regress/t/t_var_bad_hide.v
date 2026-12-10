// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2003 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;

  // Check that the lint_on is obeyed.
  // verilator lint_off VARHIDDEN
  // verilator lint_on  VARHIDDEN

  integer top;

  task x;
    output top;
    begin
    end
  endtask

  initial begin
    begin : lower
      integer top;
    end
  end

  parameter X = 1;
  for (genvar X = 0; X < 2; X++) begin : gen_param
  end

  genvar g;
  for (g = 0; g < 2; g = g + 1) begin : gen_index
    if (1) begin : gen_lower
      localparam g = 3;
    end
  end

endmodule
