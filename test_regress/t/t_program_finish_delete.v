// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

program pgm (
    input logic done
);
  initial @(posedge done);
endprogram

module t (
    input logic done
);
  pgm pgm (.done(done));
endmodule
