// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2023 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t;
  int tim1;
  int tim2;
  real rtim1;
  real rtim2;
  logic [3:0] gap = 4'd2;

  // verilator lint_off ZERODLY
  initial begin
    tim1 = 2;
    tim2 = 3;
    // verilator lint_off WIDTHEXPAND
    #(tim1 < tim2);
    // verilator lint_on WIDTHEXPAND
    if ($time != 1) $stop;

    // verilator lint_off WIDTHEXPAND
    #(tim1);
    // verilator lint_on WIDTHEXPAND
    if ($time != 1 + 2) $stop;

    rtim1 = 2;
    rtim2 = 2.6;
    #(rtim1 + rtim2);  // Rounds up
    if ($time != 1 + 2 + 5) $stop;

    // Integral cast as operand of a real operator in a delay
    #(int'(gap) * 1.5);
    if ($time != 1 + 2 + 5 + 3) $stop;

    #(unsigned'(gap) * 1.5);
    if ($time != 1 + 2 + 5 + 3 + 3) $stop;

    #(int'(gap) ** 2.0);
    if ($time != 1 + 2 + 5 + 3 + 3 + 4) $stop;

    #(2.0 ** int'(gap));
    if ($time != 1 + 2 + 5 + 3 + 3 + 4 + 4) $stop;

    #(2.0 ** unsigned'(gap));
    if ($time != 1 + 2 + 5 + 3 + 3 + 4 + 4 + 4) $stop;

    #((int'(gap) - 4) * -1.5);
    if ($time != 1 + 2 + 5 + 3 + 3 + 4 + 4 + 4 + 3) $stop;

    $write("*-* All Finished *-*\n");
    $finish;
  end
  // verilator lint_on ZERODLY

endmodule
