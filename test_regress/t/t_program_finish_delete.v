// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Deleting a model with program initials still waiting, or never evaluated, does not
// end the simulation or hold off the end for models created later (IEEE 1800-2023 24.3).

program pgm (
    input logic done,
    input logic hold
);
  initial @(posedge done);
  initial if (hold) wait (0);
endprogram

module t (
    input logic done,
    input logic hold
);
  pgm pgm (
      .done(done),
      .hold(hold)
  );
endmodule
