// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module sub #(
    parameter int P = 1
) ();
endmodule

class Cls #(
    parameter real P = 1.0
);
endclass

module t;
  specparam dhold = 1.0;

  parameter real regsize = dhold + 1.0;  // Bad: IEEE 1800-2023 6.20.5
  localparam real LP = 2.0 * dhold;  // Bad: IEEE 1800-2023 6.20.5
  specparam dsum = dhold + 1.0;  // Ok
  parameter real OKP = 1.0;
  specparam dparam = OKP + 1.0;  // Ok

  sub #(.P(dhold)) u_pin ();  // Bad: IEEE 1800-2023 6.20.5
  Cls #(.P(dhold)) cls;  // Bad: IEEE 1800-2023 6.20.5
  if (dhold > 0.0) begin : gen_bad  // Bad: IEEE 1800-2023 27.3
  end
  sub u_def ();
  defparam u_def.P = dhold;  // Bad: IEEE 1800-2023 6.20.5
endmodule
