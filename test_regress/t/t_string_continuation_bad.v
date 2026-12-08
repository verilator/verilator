// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  // verilog_format: off
  initial begin
    $display("continued string \
x", missing_a);
    $display("""continued triple-quoted string \
x""", missing_b);
  end
  // verilog_format: on
endmodule
