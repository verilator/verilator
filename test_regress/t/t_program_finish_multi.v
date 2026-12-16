// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// The simulation ends when the program initials of all models sharing a context
// have ended, not when those of one model have (IEEE 1800-2023 24.3).

`define stop $stop

program pgm (
    input logic done
);
  initial @(posedge done);
  // A disabled initial counts as ended, so the stop is never reached
  initial begin : early
    @(posedge done);
    disable early;
    `stop;
  end
endprogram

module t (
    input logic done
);
  pgm prog1 (.done(done));
  pgm prog2 (.done(done));
endmodule
