// DESCRIPTION: Verilator: Module specialization uses shared copies, including for defaults
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Eric Mejdrich
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module leaf #(
    parameter int W = 4,
    parameter int Q[$] = '{1, 2},
    parameter type T = int
) (output int value);
  typedef logic [W-1:0] word_t;
  word_t data;
  function automatic int width_of_data();
    return $bits(data);
  endfunction
  assign value = W + Q[1] + $bits(T);
endmodule

module t #(parameter int N = 4);
  int a, b, c, d, e;
`ifdef OVERRIDE_FIRST
  leaf #(.W(8), .Q('{3, 5}), .T(byte)) changed1 (c);
`endif
  leaf omitted (a);
  leaf #(.W(4), .T(int)) explicit_default (b);
`ifndef OVERRIDE_FIRST
  leaf #(.W(8), .Q('{3, 5}), .T(byte)) changed1 (c);
`endif
  leaf #(.W(8), .Q('{3, 5}), .T(byte)) changed2 (d);
  leaf #(.W(N)) scaled (e);

  initial begin
`ifdef EXPECT_N
    `checkd(N, `EXPECT_N);
`endif
    `checkd(a, 38);
    `checkd(b, 38);
    `checkd(c, 21);
    `checkd(d, 21);
    `checkd(e, N + 34);
    // Hierarchical references must resolve inside the selected specialization.
    `checkd(omitted.width_of_data(), 4);
    `checkd(explicit_default.width_of_data(), 4);
    `checkd(changed1.width_of_data(), 8);
    `checkd(changed2.width_of_data(), 8);
    `checkd(scaled.width_of_data(), N);
    `checkd($bits(omitted.data), 4);
    `checkd($bits(explicit_default.data), 4);
    `checkd($bits(changed1.data), 8);
    `checkd($bits(changed2.data), 8);
    `checkd($bits(scaled.data), N);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
